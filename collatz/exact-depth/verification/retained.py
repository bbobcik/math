"""Finite rational checks for the digit comparison in Appendix B.

Exhaust small trees using their actual leaf counts. Use two different
subsets of times to exercise both cancellation and the discarded tail.
The cutoffs here test finite identities, not the asymptotic tail bound.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb

from counts import increment, leaves


def binomial(k, j):
    return Q(comb(k, j) * 3**(k-j), 4**k) if 0 <= j <= k else Q(0)


def clock(i, s):
    """Return parent densities and signed increments for success i+1 at s."""
    child = Counter()
    parent = Counter()
    prob = Q(3**(s-i-1), 4**s)
    modulus = 3**(i+1)
    for earlier in combinations(range(1, s), i):
        x = sum(3**r * pow(2, -v, modulus)
                for r, v in enumerate((*earlier, s))) % modulus
        child[x] += prob
        parent[x % 3**i] += prob
    scale = 2 * 3**(i-1) if i else 1
    return {x: scale * value for x, value in parent.items()}, increment(child, i)


def projection(k, precision):
    """Average normalized leaf counts directly over all compatible roots."""
    table = Counter()
    for x in range(3**(k+1)):
        if x % 3:
            for j, count in leaves(x, k).items():
                table[x % 3**precision, j] += count
    scale = Q(3**k, 4**k * (2 * 3**k if not precision else 3**(k+1-precision)))
    return {key: scale * count for key, count in table.items()}


def quotient(square, den):
    if not den:
        assert not square
        return Q(0)
    return square / den


def check(k, length, sparse):
    roots = [x for x in range(3**length) if x % 3]
    rows = [projection(k, i) for i in range(length)]
    times = {(i, s): clock(i, s) for i in range(length)
             for s in range(i+1, k+1) if not sparse or (s-i) % 2}
    lhs = mid = rhs = Q(0)
    for x in roots:
        total = Counter()
        maximum = Counter()
        for i in range(length):
            contributions = Counter()
            parents = Counter()
            for (index, s), (mass, noise) in times.items():
                if i != index:
                    continue
                a = mass.get(x % 3**i, Q(0))
                delta = noise[x % 3**(i+1)]
                coeff = [binomial(k-s, j-i-1) - binomial(k, j) for j in range(k+1)]
                # The same signed vector, extended by two independent ticks.
                for j in range(k+3):
                    conv = sum(coeff[m] * binomial(2, j-m) for m in range(k+1))
                    assert conv == binomial(k+2-s, j-i-1) - binomial(k+2, j)
                rhs += sum(map(abs, coeff)) * quotient(delta**2, a)
                for j, value in enumerate(coeff):
                    contributions[j] += value * delta
                    parents[j] += abs(value) * a
            for j in range(k+1):
                # Using the retained parent mass in place of P_i f gives
                # a smaller denominator and tests the zero convention.
                kept = sum(mass.get(x % 3**i, Q(0)) for (h, _), (mass, _) in times.items()
                           if h == i)
                den = rows[i].get((x % 3**i, j), Q(0)) + binomial(k, j) * kept
                assert den >= parents[j]
                maximum[j] = max(maximum[j], den)
                total[j] += contributions[j]
                mid += quotient(contributions[j]**2, den)
        lhs += sum(quotient(total[j]**2, maximum[j]) for j in range(k+1))
    # Uniform integration divides all three sums by the same root count.
    assert 0 < lhs <= mid <= rhs, (k, length, sparse, lhs, mid, rhs)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    for depth in range(2, 7):
        for sparse in (False, True):
            check(depth, min(depth, 4), sparse)
    print("Signed convolution, parent domination and both energy bounds agree through depth 6.")
