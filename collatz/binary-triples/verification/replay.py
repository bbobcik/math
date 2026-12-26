"""Independent integer checks for the two appendices and sample positive lifts.

Supply the text rows of potentials.cpp on stdin. No Lean data structures or
search routines are imported. Run with assertions enabled.
"""

import sys
from fractions import Fraction
from math import gcd

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def triples(x):
    return (x & (x >> 1) & (x >> 2)).bit_count()


def phases():
    """Find the periodic phases by inverse bit removal at denominator 805."""
    result = {}
    for start in range(806):
        b = start
        seen = set()
        while b not in seen and b % 8 != 805 % 8:
            seen.add(b)
            b = (b + 805 * (b % 2)) // 2
        if b in seen:
            x = Fraction(start, 805)
            result.setdefault(x.denominator, set()).add(x.numerator)
    assert set(result) == {1, 5, 7, 23}
    for q, group in result.items():
        for d in (2, 3):
            assert {d * b % q for b in group} == group
    return result


def large(groups):
    """Test potential differences directly, without running relaxation."""
    rows = {}
    for line in sys.stdin:
        d, b, *values = map(int, line.split())
        assert (d, b) not in rows
        rows[d, b] = values
    grids = {
        1: (18, 111),
        5: (15, 76),
        -5: (17, 98110),
        7: (15, 76),
        -7: (16, 176236),
        23: (17, 187),
        -23: (15, 241229),
    }
    assert set(rows) == {(d, b) for d in grids for b in groups[abs(d)]}
    total_vertices = total_edges = 0
    for d, (k, maximum) in grids.items():
        q = abs(d)
        scale = 2**k
        half = scale // 2
        bits = (q * scale).bit_length() - 1
        highest = vertices = edges = 0
        for b in groups[q]:
            row = rows[d, b]
            assert len(row) == half and min(row) >= 0
            highest = max(highest, max(row))
            # Normalize each possible successor by its actual bit length.
            dest = {f: rows[d, 3 * b * pow(f, -1, q) % q] for f in (2, 4)}
            for i, potential in enumerate(row, half):
                left = b * scale + (i if d > 0 else -i - 1)
                lo = (left << bits) // (q * scale)
                hi = (((left + 1) << bits) - 1) // (q * scale)
                assert lo <= hi <= lo + 1
                hits = min(triples(lo), triples(hi))
                weight = 3 * hits - 4 if d > 0 else 3000 * hits - 4001
                first = 3 * i - int(d < 0)
                for j in range(first, first + 4):
                    f = 2 ** (j.bit_length() - k)
                    assert half <= j // f < scale
                    assert dest[f][j // f - half] <= potential + weight
                    # Different candidates can normalize to the same bin.
                    # Count each inequality only after checking it.
                    edges += 1
                vertices += 1
        assert highest == maximum and highest <= 250000
        assert vertices == half * len(groups[q]) and edges == 4 * vertices
        print(f"{d:+}: {vertices} vertices, {edges} edge tests, maximum {highest}")
        total_vertices += vertices
        total_edges += edges
    assert (total_vertices, total_edges) == (1654784, 6619136)
    print(total_vertices, "vertices,", total_edges, "edge tests")


def step(a, d):
    """Positive magnitude and signed denominator. Zero records a sign exit."""
    v = 3 * a + d
    if v <= 0:
        return 0, 0
    g = 0
    while v % 2 == 0:
        g += 1
        v //= 2
    return v, g


def hits(a, d):
    return triples(a * pow(d, -1, 2**24) % 2**24)


def small(groups):
    closure = set()
    marked = set()
    cycles = []
    total = eligible = exceptions = 0
    for d in (1, 5, -5, 7, -7, 23, -23):
        q = abs(d)
        cutoff = {1: 17, 5: 19, 7: 19, 23: 22}[q]
        survivors = []
        for a in range(1, 2**cutoff, 2):
            if (a if d < 0 else -a) % q not in groups[q]:
                continue
            total += 1
            eligible += d == -23
            x = a
            trail = {}
            while x >= a and x not in trail:
                trail[x] = len(trail)
                x, _ = step(x, d)
                assert len(trail) <= 200
            if d == -23 and (2743 in trail or x in marked):
                marked.add(a)
            if x < a:
                continue
            survivors.append(a)
            closure.update((d, y) for y in trail)
            if x != a:
                exceptions += 1
                continue
            p = len(trail)
            s = sum(step(y, d)[1] for y in trail)
            c = sum(hits(y, d) for y in trail)
            assert 3 * c + 36 * s >= 61 * p
            if d < 0 and a != 2743:
                assert 3000 * c >= 4001 * p
            cycles.append((d, a, p, s, c))
        print(d, "survivors", survivors)
    assert (total, eligible, len(marked)) == (2940327, 1002984, 7820)
    assert (len(closure), exceptions, len(cycles)) == (124, 9, 14)
    print("Signed denominator, minimum, period, gap sum, copies", cycles)
    return marked


def origins(marked):
    low = duration = latest = 0
    good = {}
    for a in marked:
        x = a
        w = t = 0
        while x != 2743:
            w += 3 * triples((9 * x) % 16) - 4
            low = min(low, w)
            x, _ = step(x, -23)
            t += 1
            assert t <= 85
        duration = max(duration, t)
        x = a
        gaps = cost = 0
        scores = []
        for n in range(1, 70):
            if 24 <= n - 1 < 36:
                scores.append(cost - 32)
            cost += hits(x, -23)
            x, g = step(x, -23)
            gaps += g
            if 3**n < 2**gaps:
                latest = max(latest, n)
                break
        else:
            good[a] = scores
    assert (low, duration, latest) == (-213, 85, 69)
    assert set(good) == {2451, 2743}
    assert good[2451] == [0, 0, 0, 3, 5, 9, 12, 13, 13, 14, 16, 16]
    assert all(x <= y for x, y in zip(good[2451], good[2743]))
    print(
        "Minimum weight, last visit time, latest slope failure", low, duration, latest
    )
    print("Corrections by starting phase", good)


groups = phases()
large(groups)
origins(small(groups))


# Lift prescribed odd gaps by solving backwards modulo successively larger powers of two.
def lift(gaps, k, target):
    m = 1 << k
    x = target[0] * pow(target[1], -1, m) % m
    for g in gaps[::-1]:
        m <<= g
        x = ((x << g) - 1) * pow(3, -1, m) % m
    x += m
    while x % 3:
        x += m
    return x


def test(gaps, k, x, strict):
    y = x
    seen = set()
    costs = []
    bad = []
    for j, g in enumerate(gaps):
        assert y > 1 and y % 2 and y not in seen
        seen.add(y)
        r = y % (1 << k)
        costs.append((r & (r >> 1) & (r >> 2)).bit_count())
        t = 3 * y + 1
        assert t & -t == 2**g
        y = t >> g
        if y <= x:
            bad.append(j + 1)
    assert y > x and bool(bad) != strict
    return costs


G = list(map(int, "111121221232"))
C = [3, 2, 4, 3, 1, 0, 1, 2, 0, 0, 0, 0]
for a, b, k in [(32, 2, 24), (128, 10, 32), (512, 40, 48), (1024, 81, 60)]:
    g = G * a + [1, 2, 2] * b
    c = test(g, k, lift(g, k, (23, 5)), True)
    assert c[: 12 * a - k] == (C * a)[:-k] and c[12 * a :] == [0, 0, 1] * b
    print("switch", len(g), k, sum(c))
# Below 24 bits, the switch loss depends on the observation width,
# even if the lift itself uses 24. Compute floor((12 log2 3 - 19) N)
# exactly from a bit length. Include a very short negative stretch.
for length in (4, 390):
    positive = (3 ** (12 * length)).bit_length() - 1 - 19 * length
    negative = length - positive
    gaps = [G[i % 12] for i in range(negative)]
    gaps += [[1, 2, 2][i % 3] for i in range(positive)]
    end = [23, 37, 29][positive % 3]
    x = lift(gaps, 24, (end, 5))
    for k in range(1, 24):
        scores = test(gaps, k, x, True)
        assert 3 * sum(scores) <= 4 * length - 3 * positive + 24 + 3 * k**2
        if k <= 2:
            assert sum(scores) == 0
print("Switch upper bounds hold at widths 1 through 23.")

for r in (85, 100, 200):
    g = G[8:] + G * r
    k = 2 * len(g)
    c = test(g, k, lift(g, k, (-2743, 23)), False)
    assert c == [0] * 4 + C * r
    print("endpoint only", len(g), k, sum(c))

# Appendix B and the backward step. Check the first 22 states,
# including the initial one, for each unit at denominator 69.

for b in range(69):
    if gcd(b, 69) == 1:
        for _ in range(22):
            if b % 8 == 69 % 8:
                break
            b = (b + 69 * (b % 2)) // 2
        else:
            raise AssertionError("unit without a forced hit")

# Test the table on genuine inputs for each remainder. These examples
# can falsify the construction, but cannot prove eventual minimality.
corrections = [0, 0, 0, 3, 5, 9, 12, 13, 13, 14, 16, 16]
for r, adjustment in enumerate(corrections):
    n = 120 + r
    a = 2451
    gaps = []
    for _ in range(n):
        a, g = step(a, -23)
        gaps.append(g)
    for k in (24, 2 * n):
        x = lift(gaps, k, (-a, 23))
        assert x % 12 == 3
        assert sum(test(gaps, k, x, True)) == 160 + adjustment
        if k == 24:
            for width in range(1, 24):
                assert sum(test(gaps, width, x, True)) <= 160 + adjustment
print("Positive lifts agree in all twelve residue classes.")
