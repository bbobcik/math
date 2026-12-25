"""Finite checks for the uniform limits paper, using exact integer arithmetic.

The primary enumeration runs the shortcut map forward. A separate inverse
walk, a ternary residue test and the marked block telescope use different
representations of the same words. These are checks of identities, examples
and boundary conventions. Small blocks do not test the asymptotic estimate
at the block length 2**60.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

P, Q0 = Q(1, 4), Q(3, 4)
ROOTS = tuple(x for x in range(-8, 9) if x % 3)


def tick(x):
    """The odd operation already includes one division by two."""
    return (3 * x + 1) // 2 if x % 2 else x // 2


def level(root, k, pruned=True):
    """Return pairs of leaves and words, in order from root to leaf."""
    paths = [(root, ())] if root % 3 or not pruned else []
    for _ in range(k):
        children = []
        for x, word in paths:
            children.append((2 * x, word + (0,)))
            y, r = divmod(2 * x - 1, 3)
            if r == 0 and (not pruned or y % 3):
                children.append((y, word + (1,)))
        paths = children
    return paths


def forward_check(depth=11):
    """Use a provably sufficient search interval, including negative starts.

    Each inverse tick increases the absolute value by at most a factor two
    at a nonzero integer. Thus one interval contains all the needed levels
    for every root with |x| <= 8. Read every parity before taking its tick.
    """
    bound = 8 * 2**depth
    records = defaultdict(set)
    for z in range(-bound, bound + 1):
        if z % 3 == 0:
            continue
        x, bits = z, ()
        for k in range(depth + 1):
            assert x % 3
            if abs(x) <= 8:
                records[x, k].add((z, bits))
            bits = (x % 2,) + bits
            x = tick(x)

    for x in ROOTS:
        for k in range(depth + 1):
            paths = level(x, k)
            assert records[x, k] == set(paths)
            assert len(paths) == len({z for z, _ in paths})
            # A change in the root above digit k+1 preserves all choices.
            assert [w for _, w in paths] == [w for _, w in level(x + 3**(k+1), k)]
    assert level(5, 1, False) == [(10, (0,)), (3, (1,))]
    assert level(5, 1) == [(10, (0,))]
    assert sorted(level(1, 4)) == [(1, (0, 1, 0, 1)), (4, (0, 1, 0, 0)),
                                  (5, (0, 0, 0, 1)), (16, (0, 0, 0, 0))]
    print(f"Forward and inverse enumerations agree on {len(records)} signed root/depth pairs")


def visits(depth=18):
    """Stop the independent walk immediately at 1, including at time zero.

    A negative starting integer cannot reach 1. For a positive start the
    same factor-two bound gives the complete search interval [1,2**depth].
    """
    first = defaultdict(dict)
    for z in range(1, 2**depth + 1):
        if z % 3 == 0:
            continue
        x, odds = z, 0
        for k in range(depth + 1):
            if x == 1:
                first[k][z] = odds
                break
            odds += x % 2
            x = tick(x)
    # The pure doubling word attains the upper endpoint of each
    # search interval and has no odd input before its first arrival.
    for k in range(depth + 1):
        assert first[k][2**k] == 0
    assert first[0] == {1: 0} and first[1] == {2: 0}
    for k in range(2, depth + 1):
        before = {z for z, _ in level(1, k-2)}
        now = {z for z, _ in level(1, k)}
        assert before <= now and now - before == first[k].keys()
        assert first[k] == {z: sum(w) for z, w in level(4, k-2)}
    assert (len(level(1, 14)), len(level(1, 12)), len(first[14])) == (59, 34, 25)
    print(f"First visits and their odd counts agree through depth {depth}, including 59 - 34 = 25")


def densities(root, word):
    """Return H_0,...,H_M with a common denominator 2**len(word) cleared.

    Unlike the inverse enumerator, this computation never divides a vertex
    by three. Appending a success changes only the next and finer trits.
    """
    powers = [len(word) - i - 1 for i, bit in enumerate(word) if bit]
    y = sum(3**j * 2**power for j, power in enumerate(powers))
    diff = 2**len(word) * root - y
    return [3**j if diff % 3**j == 0 else 0 for j in range(len(powers)+1)]


def marked_blocks():
    """Compare every signed history mass with direct counts.

    All entries below are multiplied by 4**k. The product probability then
    has numerator 3**number_of_zeros, and a legal full word pays 3**k.
    The older prefix pays 3**cut followed by the trial block probability.
    """
    cases = 0
    for b in range(1, 5):
        for k in range(b, 10, b):
            cut = k - b

            def label(w):
                return tuple(sum(w[:i]) for i in range(b, k+1, b))

            for x in range(-5, 6):
                signed, full, fresh = Counter(), Counter(), Counter()
                by_trit, absolute = Counter(), Counter()
                for word in product((0, 1), repeat=k):
                    v = label(word)
                    hits = densities(x, word)
                    old = densities(x, word[:cut])
                    assert old == hits[:len(old)]
                    cost = 3**(k-sum(word))
                    increments = [hits[j+1] - hits[j] for j in range(sum(word[:cut]), sum(word))]
                    assert sum(increments) == hits[-1] - old[-1]
                    signed[v] += cost * sum(increments)
                    for j, change in enumerate(increments, start=sum(word[:cut])):
                        by_trit[j, v] += cost * change
                        absolute[j] += cost * abs(change)
                    cases += 1
                for _, w in level(x, k, False):
                    full[label(w)] += 3**k
                for _, w in level(x, cut, False):
                    for suffix in product((0, 1), repeat=b):
                        fresh[label(w + suffix)] += 3**(cut + b - sum(suffix))
                full.subtract(fresh)  # Ordinary Counter subtraction would discard negative masses.
                assert all(signed[v] == full[v] for v in signed.keys() | full.keys())
                if (b, k, x) == (2, 2, 1):
                    assert [by_trit[0, (m,)] for m in range(3)] == [0, 3, -1]
                    assert absolute[0] == 10
    print(f"Signed history telescope, {cases:,} words with roots including zero and nonunits")


def probes():
    """Single-success and all-success tests in the *unpruned* tree."""
    tests = 0
    for b in (2, 4, 6, 8):
        for y in range(-90, 91):
            counts = Counter(sum(w) for _, w in level(y, b, False))
            assert counts[1] == (b//2 if y % 3 else 0)
            assert counts[b] == int((y+1) % 3**b == 0)
            tests += 1
        # An even block suffices for the one-success count. The rotation
        # also needs 2**b to be nontrivial modulo 9. Length six is a
        # deliberate negative control for the latter hypothesis.
        if b == 6:
            assert pow(2, b, 9) == 1
            continue
        # The three rotations of a finer class average to the coarser
        # density. Check each label in a full residue system at each n.
        for n in range(1, b):
            q = 3**n
            step = pow(2, b * 3**(n-1), 3*q)
            assert step % q == 1 and step != 1
            for y in range(3*q):
                hits = sum((y * pow(step, j, 3*q) + 1) % (3*q) == 0 for j in range(3))
                assert hits == int((y+1) % q == 0)
                tests += 1
    print(f"Endpoint probes and three-lift identities, {tests:,} cases")


def binomial(k, i):
    return comb(k, i) * P**i * Q0**(k-i) if 0 <= i <= k else Q(0)


def illustrations():
    """Reproduce the diagram, level table and histogram in the synopsis.

    Compare integers in the last displayed decimal place. The histogram
    uses percentages, so one such unit is 1/100000 of the probability.
    """
    sizes = [len(level(1, k)) for k in range(4, 15, 2)]
    assert sizes == [4, 6, 10, 20, 34, 59]
    assert [round(1000 * n * Q0**k) for k, n in zip(range(4, 15, 2), sizes)] == [
        1266, 1068, 1001, 1126, 1077, 1051]
    actual = Counter(sum(w) for _, w in level(1, 14))
    assert actual == dict(enumerate([1, 5, 10, 15, 12, 10, 5, 1]))
    trial = [binomial(14, m) for m in range(15)]
    combined = trial[:10] + [sum(trial[10:])]
    assert [round(100000 * p) for p in combined] == [
        1782, 8315, 18016, 24021, 22019, 14680, 7340, 2796, 816, 181, 34]
    # At 1, the prefix 0100 ends at 4. The proposed next bit asks for
    # 7/3. Swapping the final pair preserves all three block totals.
    assert (4, (0, 1, 0, 0)) in level(1, 4)
    assert (5, (0, 1, 0, 0, 0, 1)) in level(1, 6)
    assert not any(w == (0, 1, 0, 0, 1, 0) for _, w in level(1, 6))
    print("Synopsis level counts, histogram and replacement word agree")


def averages(depth=7):
    """Average *before* normalizing. This checks the factor for Haar units.

    At depth k use one complete period 3**(k+1), omitting all multiples
    of three. Each word with m ones appears at two of the lifts modulo
    3**(m+1), repeated 3**(k-m) times in this longer period.
    """
    cases = 0
    for k in range(depth+1):
        hits = Counter(w for x in range(3**(k+1)) if x % 3 for _, w in level(x, k))
        assert sum(hits.values()) * Q0**k == 2 * 3**k
        for w in product((0, 1), repeat=k):
            assert hits[w] == 2 * 3**(k-sum(w))
            cases += 1
    print(f"Root averages and pruning for {cases} words over complete ternary periods")


def forced_pairs():
    """Test full count histograms on both sides of zero, including depth zero."""
    for x in range(-59, 61, 3):
        for k in range(13):
            longer = Counter(sum(w) for _, w in level(x, k+1))
            shorter = Counter(sum(w) for _, w in level(2*x, k))
            assert longer == shorter

    # A finite example for the conclusion. Retain the exact counts so
    # a reader can check both rounded decimals without estimating a limit.
    counts = Counter(sum(w) for _, w in level(1, 40))
    size = sum(counts.values())
    odds = sum(i*c for i, c in counts.items())
    assert round(Q0**40 * size, 4) == Q(10227, 10000)
    assert round(Q(odds, size) - 10, 4) == Q(-1474, 10000)
    print(f"520 forced pairs. Root 1 at depth 40: {size} leaves, {odds} odd inputs")


def falling(n, t):
    return prod(range(n-t+1, n+1))


def histograms(depth=14):
    """Reconstruct each mass, checking the sign and both edge bins.

    Write the defect at t as the new mass minus the old mass convolved
    with one trial. Its zeroth and centered first moments give the exact
    coefficients for an affine approximation at any later depth.
    """
    cases = 0
    for x in ROOTS:
        defects = []
        prev = Counter()
        for k in range(depth + 1):
            counts = Counter(sum(w) for _, w in level(x, k))
            mass = Counter({m: count * Q0**k for m, count in counts.items()})
            defects.append([mass[m] - Q0 * prev[m] - P * prev[m-1] for m in range(k+1)])
            assert sum(map(sum, defects)) == sum(mass.values())
            moment = sum((i-t*P)*v for t, a in enumerate(defects) for i, v in enumerate(a))
            assert moment == sum((i-k*P)*v for i, v in mass.items())
            # Reconstruct through k+1, one past the binomial support,
            # since the signed correction can have a nonzero last entry.
            residual = []
            for m in range(k+2):
                exact = sum(v * binomial(k-t, m-i)
                            for t, a in enumerate(defects) for i, v in enumerate(a))
                assert exact == mass[m]
                residual.append(exact - sum(mass.values()) * binomial(k, m)
                                - moment * (binomial(k, m-1) - binomial(k, m)))
                cases += 1
            assert sum(residual) == sum(i*r for i, r in enumerate(residual)) == 0
            assert residual[-1] == -moment * P**k
            prev = mass
    for k in range(depth+1):
        diff = [abs(binomial(k, m-1) - binomial(k, m)) for m in range(k+2)]
        assert sum(diff) == 2 * binomial(k, (k+1)//4)
        for t in range(k+1):
            for m in range(k+1):
                for i in range(t+1):
                    ratio = Q(falling(m, i)*falling(k-m, t-i), falling(k, t)) / P**i / Q0**(t-i)
                    assert ratio * binomial(k, m) == binomial(k-t, m-i)
    print(f"Defect, mean and signed-bin identities, {cases:,} bins through depth {depth}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all exact checks are enabled.")
    forward_check()
    visits()
    forced_pairs()
    marked_blocks()
    probes()
    histograms()
    illustrations()
    averages()
