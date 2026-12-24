"""Check finite pruned tree counts using exact integer arithmetic.

Run python3 inverse_trees.py.
The reference extrema are the first ten rows of Applegate and Lagarias,
On the Distribution of 3x+1 Trees, Table 1, p. 9 of the linked preprint.
Compare two inverse counts through depth ten and check both signs
by brute-force forward iteration from depth zero through seven.
"""

from itertools import combinations
from math import comb


def check(ok, *where):
    """Keep checks active even when Python runs with optimization."""
    if not ok:
        raise ValueError(f"Tree count mismatch at {where}")


# Pairs (smallest, largest) among roots prime to three.
EXTREMES = ((1, 2), (1, 3), (1, 4), (2, 6), (2, 8),
            (3, 10), (4, 14), (5, 18), (6, 24), (9, 32))


def next_layer(old):
    """Use one inverse tick, retaining only units as children.

    The old period is sufficient after taking either branch, because
    the new root is known to one more trit before division by three.
    """
    period = len(old)
    layer = [0] * (3 * period)
    for z in range(len(layer)):
        if z % 3:
            layer[z] = old[2 * z % period]
            earlier, remainder = divmod(2 * z - 1, 3)
            if not remainder and earlier % 3:
                layer[z] += old[earlier % period]
    return layer


def by_positions(k):
    """Choose positions for the inverse odd steps, then recover the legal roots.

    A position i in 1..k means that the i-th step going backwards uses
    the odd preimage. Any steps left after the last such position are
    forced doublings. For each of the two unit trits after the last
    division, the gap list specifies one root class modulo 3^(m+1).
    """
    total = 3**(k + 1)
    result = [0] * total
    for m in range(k + 1):
        modulus = 3**(m + 1)
        added = 0
        for positions in combinations(range(1, k + 1), m):
            gaps = [b - a for a, b in zip((0,) + positions, positions)]
            for last in (1, 2):
                z = last
                for gap in reversed(gaps):
                    z = ((3 * z + 1) * pow(2, -gap, modulus)) % modulus
                for root in range(z, total, modulus):
                    result[root] += 1
                    added += 1
        check(added == 2 * comb(k, m) * 3**(k - m), "mass by odd count", k, m)
    return result


def check_forward(k, layer):
    """Run the signed forward map without generating any inverse branches.

    Check every unit target with absolute value below 3^(k+1). For either
    parity, |x| <= 2|T(x)| on integer units, so the input interval covers
    every possible leaf. Only the final comparison uses periodicity.
    """
    radius = 3**(k + 1) - 1
    limit = (2**k) * radius
    counts = [0] * (2 * radius + 1)
    for x in range(-limit, limit + 1):
        if x % 3 == 0:
            continue
        y = x
        for _ in range(k):
            y = y // 2 if y % 2 == 0 else (3*y + 1) // 2
        if abs(y) <= radius:
            counts[y + radius] += 1
    for z, actual in enumerate(counts, -radius):
        expected = layer[z % len(layer)]
        check(actual == expected, "forward", k, z, actual, expected)


def census():
    """Compare every class, including both extreme and average tests."""
    layer = [0, 1, 1]
    check(layer == by_positions(0), "empty path")
    check_forward(0, layer)
    for k, expected in enumerate(EXTREMES, 1):
        layer = next_layer(layer)
        if k <= 7:
            check_forward(k, layer)
        check(layer == by_positions(k), "exact vectors", k)
        check(sum(layer) == 2 * 4**k, "average", k)
        # A zero on a unit would be a failure. Never discard it by value.
        units = [n for z, n in enumerate(layer) if z % 3]
        check((min(units), max(units)) == expected, "extrema", k)
        print("Depth, roots, minimum, maximum", k, 2 * 3**k, *expected)


if __name__ == "__main__":
    census()
