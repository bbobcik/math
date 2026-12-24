"""Exact finite checks for critical-patterns. Run with Python 3, without -O."""

from fractions import Fraction
from math import comb

C = Fraction(3, 2)


def forward(x, k):
    """Return the root and the inverse word, reading the forward bits backwards."""
    bits = []
    for _ in range(k):
        bits.append(str(x % 2))
        x = (3*x + 1)//2 if x % 2 else x//2
    return x, "".join(reversed(bits))


def enumerate_layers(k):
    """Count all paths by odd count at one representative per unit class.

    Write the positive start as r + 2^k t. Its first k parities depend
    only on r. Each odd step contributes a factor three to the change
    of the final value, so the possible roots are y + 3^m t for t >= 0.
    A unit start stays a unit throughout the forward orbit. A nonunit
    start must be discarded even if its final image is a unit.
    """
    limit = 3**(k+1)
    rows = {a: [0]*(k+1) for a in range(1, limit) if a % 3}
    # Pool the number of overlapping 11 starts separately at each odd count.
    pairs = [0]*(k+1)
    for r in range(2**k):
        y, word = forward(r, k)
        m = word.count("1")
        hits = sum(word.startswith("11", i) for i in range(k-1))
        for t, a in enumerate(range(y, limit, 3**m)):
            start = r + 2**k*t
            if a % 3 and start % 3:
                rows[a][m] += 1
                pairs[m] += hits
    return rows, pairs


def words_at(a, k):
    """Solve y + 3^m t = a for signed t, retaining only unit starts."""
    words = set()
    for r in range(2**k):
        y, word = forward(r, k)
        t, remainder = divmod(a-y, 3**word.count("1"))
        start = r + 2**k*t
        if not remainder and start % 3:
            assert forward(start, k) == (a, word)
            words.add(word)
    return words


def critical_mass(a, k):
    return sum(C**word.count("1") for word in words_at(a, k))


def mass(row, w):
    return sum(count*w**m for m, count in enumerate(row))


def check(k):
    rows, pairs = enumerate_layers(k)
    # Under the critical mass pooled over roots, the bits are independent
    # with bias 1/3. Every one of the k-1 possible pairs has mean 1/9.
    if k >= 2:
        assert mass(pairs, C)*9 == (k-1)*len(rows)*C**k
    for m in range(k+1):
        assert sum(row[m] for row in rows.values()) * 3**m == len(rows)*comb(k, m)
    root = 3**(k+1) - 1
    row = rows[root]
    fixed = words_at(-1, k)
    assert fixed == words_at(root, k)
    assert len(fixed) == sum(row)
    # Before its first doubling the path stays at -1. The all-odd path
    # contributes C^k, and each remaining suffix of length j starts at -2.
    assert mass(row, C) == C**k + sum(
        C**(k-1-j)*critical_mass(-2, j) for j in range(k))
    assert row[k] == 1
    assert forward(3*2**k - 1, k) == (root, "1"*k)
    maximum = max(mass(layer, C) for layer in rows.values())
    for w in (Fraction(8, 5), Fraction(2), Fraction(7)):
        # E >= j means m <= k-j. Include equality at both endpoints.
        for j in range(k+1):
            probability = mass(row[:k-j+1], w) / mass(row, w)
            assert probability <= (C/w)**j * maximum/C**k
    if k == 5:
        assert row == [1, 2, 1, 1, 1, 1] and mass(row, 2) == 65
        leaves = [23296, 7765, 7760, 2584, 860, 286, 95]
        words = ["00000", "00001", "10000", "11000", "11100", "11110", "11111"]
        assert [forward(a, k) for a in leaves] == [(root, word) for word in words]
    return len(rows)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the finite checks.")
    total = sum(check(k) for k in range(10))
    print(f"Verified {total:,} root-depth pairs at depths 0 through 9.")
