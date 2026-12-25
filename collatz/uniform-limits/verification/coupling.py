"""Construct small joint laws exactly, including the fixed-total extension.

Every probability is a Fraction. We enumerate possible outcomes of each
randomization, rather than estimating agreement frequencies by simulation.
Small block sizes test the deterministic matching and tail argument only.
They cannot establish a decay law for a growing sequence of horizons.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb

from counts import P, Q0, binomial, level


def normalized(weights):
    """Use only the positive support, so empty fibers are never divided by."""
    mass = sum(weights.values())
    assert mass > 0
    return {w: Q(v, mass) for w, v in weights.items() if v}


def prefixes(root, k, t, m):
    """One intermediate law. The prefix is a tree word, or trials if root is None.

    Only the t real ticks have been exposed. The remaining k−t ticks are
    provisional trials, so a specified total weights an exposed prefix by
    its binomial completion probability. At t=k only legal totals survive.
    """
    if root is None:
        weights = {w: P**sum(w) * Q0**(t-sum(w)) for w in product((0, 1), repeat=t)}
    else:
        weights = {w: Q0**t for _, w in level(root, t)}
    if m is not None:
        weights = {w: v * binomial(k-t, m-sum(w)) for w, v in weights.items()}
    return normalized(weights)


@lru_cache(maxsize=None)
def draws(remaining, d, left, right):
    """Use one common uniform threshold for each of the d draws.

    These are the four lengths of intersections of the success and
    failure intervals. Conditional on the two outcomes, recurse using
    the remaining successes. Outcomes of probability zero are skipped.
    """
    assert 0 <= left <= remaining and 0 <= right <= remaining
    if not d:
        return {((), ()): Q(1)}
    a, b = Q(left, remaining), Q(right, remaining)
    weights = {(1, 1): min(a, b), (1, 0): max(a-b, 0),
               (0, 1): max(b-a, 0), (0, 0): 1-max(a, b)}
    out = {}
    for (i, j), p in weights.items():
        if p:
            assert abs((left-i)-(right-j)) <= abs(left-right)
            for (w, v), q in draws(remaining-1, d-1, left-i, right-j).items():
                out[(i,)+w, (j,)+v] = p*q
    return out


@lru_cache(maxsize=None)
def extension(remaining, d, left, right):
    """Read d positions of a common permutation of the remaining slots.

    Given two required success counts, the shorter success set is a
    uniformly chosen subset of the larger one. Both individual sets are
    uniform. The preceding cumulative discrepancy can only shrink. For
    unconditioned words the entire new block is identical on both sides.
    """
    if left is None:
        return {(w, w): P**sum(w) * Q0**(d-sum(w)) for w in product((0, 1), repeat=d)}
    if left > right:
        return {(v, w): p for (w, v), p in extension(remaining, d, right, left).items()}
    assert 0 <= left <= right <= remaining
    counts = Counter()

    def block(indices):
        return tuple(int(i in indices) for i in range(d))

    for larger in combinations(range(remaining), right):
        for smaller in combinations(larger, left):
            w, v = block(smaller), block(larger)
            assert 0 <= sum(v)-sum(w) <= right-left
            counts[w, v] += 1
    law = normalized(counts)
    # The paper uses nested subsets. The formal proof does one paired
    # draw at a time. Compare the entire block law, beyond the marginals.
    assert law == draws(remaining, d, left, right)
    # Check each ordered d-bit word against its direct completion count.
    for side, need in enumerate((left, right)):
        for w in product((0, 1), repeat=d):
            rest = need - sum(w)
            ways = comb(remaining-d, rest) if 0 <= rest <= remaining-d else 0
            assert sum(p for a, p in law.items() if a[side] == w) == Q(ways, comb(remaining, need))
    return law


def label(w, d):
    """Include the short prefix and the final cut. A length-zero cut is harmless."""
    return tuple(sum(w[:j]) for j in range(len(w) % d, len(w)+1, d))


def gaps(pair, d):
    """Use signed subtraction to detect changes across consecutive cuts."""
    a, b = pair
    return tuple(x-y for x, y in zip(label(a, d), label(b, d)))


def mass_by_label(law, key):
    groups = defaultdict(dict)
    for w, p in law.items():
        groups[key(w)][w] = p
    return groups


def adjust(proposal, target, d):
    """Pair common mass in each history class, then pair the residual laws.

    The first sample is itself a pair of words. Keeping it during the match
    lets us verify the inequality for every old cut on each successful
    outcome. Only its first word is replaced at the end.
    """
    lhs = mass_by_label(proposal, lambda pair: label(pair[0], d))
    rhs = mass_by_label(target, lambda w: label(w, d))
    joint, surplus, deficit = Counter(), Counter(), Counter()
    distance = Q(0)
    for key in lhs.keys() | rhs.keys():
        a, b = lhs[key], rhs[key]
        x, y = sum(a.values()), sum(b.values())
        distance += abs(x-y) / Q(2)
        for (u, v), p in a.items():
            for w, q in b.items():
                assert gaps((u, v), d) == gaps((w, v), d)
                joint[w, v] += p * q / max(x, y)
            if x > y:
                surplus[u, v] += p * (x-y) / x
        if y > x:
            for w, q in b.items():
                deficit[w] += q * (y-x) / y
    assert sum(surplus.values()) == distance == sum(deficit.values())
    for (u, v), p in surplus.items():
        for w, q in deficit.items():
            assert label(u, d) != label(w, d)
            joint[w, v] += p * q / distance
    assert sum(joint.values()) == 1
    return joint, distance


def check_marginals(joint, root, k, t, m):
    rows, cols = Counter(), Counter()
    for (w, v), p in joint.items():
        assert isinstance(p, Q) and p > 0 and len(w) == len(v) == t
        rows[w] += p
        cols[v] += p
    assert rows == prefixes(root, k, t, m)
    assert cols == prefixes(None, k, t, m)
    if t == k and m is not None:
        assert all(sum(w) == sum(v) == m for w, v in joint)
        assert len(cols) == comb(k, m) and len(set(cols.values())) == 1


def build(root, k, d, m=None):
    """One table for all thresholds, reconstructed at each extension."""
    r = k % d
    a, b = prefixes(root, k, r, m), prefixes(None, k, r, m)
    joint = {(w, v): p*q for w, p in a.items() for v, q in b.items()}
    check_marginals(joint, root, k, r, m)
    costs = {}
    for t in range(r, k, d):
        proposal = Counter()
        for (w, v), p in joint.items():
            left, right = (None, None) if m is None else (m-sum(w), m-sum(v))
            for (u, z), prob in extension(k-t, d, left, right).items():
                prior = sum(w)-sum(v)
                later = prior + sum(u)-sum(z)
                assert abs(later) <= abs(prior)
                if m is None:
                    assert later == prior
                proposal[w+u, v+z] += p * prob
        target = prefixes(root, k, t+d, m)
        joint, costs[t+d] = adjust(proposal, target, d)
        check_marginals(joint, root, k, t+d, m)

    # If all failures ended by u−d, the discrepancy on the grid is at
    # most u−d. The interior of a block can cost at most another d.
    # In the free case the last changed block has the same tail bound.
    events = Counter()
    for pair, p in joint.items():
        grid = gaps(pair, d)
        last = max((r+j*d for j in range(1, len(grid)) if grid[j] != grid[j-1]), default=0)
        high = max(map(abs, gaps(pair, 1)))
        assert high <= max(map(abs, grid)) + d
        events[high, last] += p
    for u in range(2*d, k+d+1):
        mass = sum(p for (high, last), p in events.items()
                   if high > u or (m is None and last > u-d))
        assert mass <= sum(p for s, p in costs.items() if s > u-d)
    return len(joint)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all exact checks are enabled.")
    # Exercise each pair of feasible requirements, even those not
    # reached in the tree tests. Include the zero-length completion.
    for n in range(9):
        for d in range(min(n, 4)+1):
            for left, right in product(range(n+1), repeat=2):
                assert extension(n, d, left, right) == draws(n, d, left, right)
    free, fixed, entries = 0, 0, 0
    for x in (-5, -1, 1, 2, 5):
        for d in (2, 4):
            for k in range(9):
                entries += build(x, k, d)
                free += 1
                # Check all attainable totals, including boundaries outside
                # the central asymptotic window of the written theorem.
                for m in {sum(w) for _, w in level(x, k)}:
                    entries += build(x, k, d, m)
                    fixed += 1
    print(f"Verified {free} free and {fixed} fixed-total couplings, {entries:,} positive entries")


if __name__ == "__main__":
    main()
