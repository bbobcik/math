"""Exact finite checks of the two sampling rules and the digit decomposition."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def leaves(root, depth):
    """Count surviving paths by weight, including all returns to the root."""
    if depth == 0:
        return Counter({0: 1})
    counts = leaves(2 * root, depth - 1)
    if root % 9 in (2, 8):
        odd = leaves((2 * root - 1) // 3, depth - 1)
        counts.update({j + 1: count for j, count in odd.items()})
    return counts


def forward(root, depth):
    """A step at least halves its input, so the inclusive cutoff is exhaustive."""
    counts = Counter()
    for x in range(1, root * 2**depth + 1):
        if x % 3 == 0:
            continue
        weight = 0
        for _ in range(depth):
            weight += x % 2
            x = (3 * x + 1) // 2 if x % 2 else x // 2
        if x == root:
            counts[weight] += 1
    return counts


def increment(mass, i):
    """Convert masses on i+1 digits to child density minus parent density."""
    base = 3**i
    parent = Counter()
    for x, value in mass.items():
        parent[x % base] += value
    scale = 2 * base
    parent_scale = 1 if i == 0 else scale // 3
    return {x: scale * mass[x] - parent_scale * parent[x % base]
            for x in range(3 * base) if x % 3}


def timed(i, s, last=False):
    """Enumerate the i successes before s. Success i+1 is fixed at s.

    Its term normally has positive sign. For the auxiliary success the
    two signs select the two surviving lifts with equal probability.
    """
    mass = Counter()
    modulus = 3**(i + 1)
    signs = (-1, 1) if last else (1,)
    prob = Fraction(3**(s - i - 1), 4**s * len(signs))
    for times in combinations(range(1, s), i):
        prefix = sum(3**h * pow(2, -t, modulus) for h, t in enumerate(times))
        for sign in signs:
            mass[(prefix + sign * 3**i * pow(2, -s, modulus)) % modulus] += prob
    return increment(mass, i)


def check_depth(k):
    """Check all weights and all unit residues, including the first digit."""
    rows = {a: leaves(a, k) for a in range(3**(k + 1)) if a % 3}
    for j in range(k + 1):
        assert sum(row[j] for row in rows.values()) == 2 * comb(k, j) * 3**(k - j)
    for i in range(k + 1):
        early = {s: timed(i, s) for s in range(i + 1, k + 1)}
        final = timed(i, k + 1, last=True)
        for j in range(k + 1):
            # Each eligible root has reference mass 1/(2·3^k).
            # Multiplication by (3/4)^k leaves 1/(2·4^k) per path.
            mass = Counter()
            for a, row in rows.items():
                mass[a % 3**(i + 1)] += Fraction(row[j], 2 * 4**k)
            actual = increment(mass, i)
            remaining = j - i - 1
            for x, value in actual.items():
                predicted = 4 * final[x] if j == i else 0
                for s, delta in early.items():
                    n = k - s
                    if 0 <= remaining <= n:
                        prob = Fraction(comb(n, remaining) * 3**(n - remaining), 4**n)
                        predicted += prob * delta[x]
                assert value == predicted, (k, i, j, x, value, predicted)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    for depth in range(10):
        for root in range(1, 21):
            if root % 3:
                assert leaves(root, depth) == forward(root, depth), (root, depth)
    for depth in range(7):
        check_depth(depth)
    first = [leaves(a, 1) for a in (1, 2, 4, 5, 7, 8)]
    assert sum(row[1] for row in first) == 2
    assert sum(sum(row.values()) for row in first) == 8
    assert sum(Fraction(row[1], sum(row.values())) for row in first) / 6 == Fraction(1, 6)
    print("Forward counts through depth 9 and all digit increments through depth 6 agree.")
