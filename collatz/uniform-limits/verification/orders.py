"""Cross-check both descriptions of the higher coefficients over the rationals.

Start from the exact unnormalized histogram D_k. For the finite coefficient
of order j, divide its generating polynomial at 1+w by (1+w/4)^k.
Independently, construct the centered basis in the Lean proof by discrete
integration. Check each remainder on its full support, including k+s.

This tests finite identities. It neither samples the limiting coefficients
nor requires a numerical guess for the depth at which the error is small.
"""

from collections import Counter
from fractions import Fraction as Q
from math import comb

from counts import P, Q0, ROOTS, binomial, level


def choose_moment(values, j):
    """Coefficient of w^j after replacing z by 1+w in a polynomial."""
    return sum(comb(i, j) * a for i, a in enumerate(values))


def quotient(values, k, order):
    """Triangular division. The denominator has constant term one."""
    out = []
    for j in range(order+1):
        previous = sum(out[j-r] * comb(k, r) * P**r for r in range(1, j+1))
        out.append(choose_moment(values, j) - previous)
    return out


def centered_basis(k, order):
    """At each order choose the primitive of zero independent mean.

    The primitive at i adds the old values at 0 through i−1. Its value
    at k therefore needs the old entry k−1, while the mean uses k as well.
    """
    rows = [[Q(1)] * (k+1)]
    for _ in range(order):
        partial = [Q(0)]
        for v in rows[-1][:k]:
            partial.append(partial[-1] + v)
        mean = sum(v * binomial(k, i) for i, v in enumerate(partial))
        rows.append([v - mean for v in partial])
    return rows


def differences(k, order):
    """Coefficients of (q+pz)^k (z−1)^j by direct multiplication.

    Expanding the second factor this way avoids the recursive shift
    convention of the proof, particularly its zero left boundary.
    """
    return [[sum((-1)**(j-r) * comb(j, r) * binomial(k, i-r)
                 for r in range(j+1)) for i in range(k+j+1)]
            for j in range(order+1)]


def verify(depth=12, order=5):
    """Use all depths and all intermediate orders, starting at zero."""
    cases = 0
    histories = {x: [] for x in ROOTS}
    for k in range(depth+1):
        rows = centered_basis(k, order)
        shifted = differences(k, order)
        for x in ROOTS:
            counts = Counter(sum(w) for _, w in level(x, k))
            mass = [counts[i]*Q0**k for i in range(k+1)]
            coeffs = quotient(mass, k, order)
            assert coeffs == [sum(a*b for a, b in zip(row, mass)) for row in rows]
            assert coeffs[0] == sum(mass)
            shift = coeffs[1] / coeffs[0]
            mean = sum(i*a for i, a in enumerate(mass)) / coeffs[0]
            assert mean == k*P + shift
            variance = sum((i-mean)**2*a for i, a in enumerate(mass)) / coeffs[0]
            assert variance == k*P*Q0 + shift + 2*coeffs[2]/coeffs[0] - shift**2

            # Subtract the independent prediction at the preceding depth.
            # The increment of the quotient must be precisely the contribution
            # of this defect. At k=0 the defect is the original unit mass.
            older = histories[x]
            prior = [Q(0), *older, Q(0)]
            defect = [mass[i] - Q0*prior[i+1] - P*prior[i] for i in range(k+1)]
            cumulative = quotient(older, k-1, order) if k else [Q(0)]*(order+1)
            assert quotient(defect, k, order) == [a-b for a, b in zip(coeffs, cumulative)]
            histories[x] = mass

            # Removing the terms through j must leave a zero of order j+1
            # at z=1. Include the new right endpoint before each subtraction.
            error = mass[:]
            for j, (factor, row) in enumerate(zip(coeffs, shifted)):
                error.extend([Q(0)] * (len(row) - len(error)))
                error = [a - factor*b for a, b in zip(error, row)]
                assert len(error) == k+j+1
                assert all(choose_moment(error, r) == 0 for r in range(j+1))
                if j:
                    assert error[-1] == -factor * P**k
                cases += 1
    print(f"Higher coefficient and remainder checks, {cases:,} cases through order {order}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all exact checks are enabled.")
    verify()
