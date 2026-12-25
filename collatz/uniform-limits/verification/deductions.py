"""Finite checks for the two written deductions in §§5.2 and B.1.

Use rational arithmetic throughout. For the random series, a geometric
sum over a period gives the exact law on a finite ring. For cumulants,
a moment recurrence avoids the formal logarithm in the paper. These
tests exercise the identities at finite precision and finite depth.
They do not prove a limiting statement or estimate its rate.
"""

from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial

from counts import P, Q0, ROOTS, binomial, level
from orders import quotient


def next_precision(previous, n):
    """Use Y = 2^(-D) (1 + 3 Y') with D geometric on {1, 2, ...}.

    Y' has the same law as Y and is independent of D. Its residue
    modulo 3^(n-1) suffices because the factor 3 restores one digit.
    Summing all gaps in a residue class avoids a numerical tail cutoff.
    """
    modulus = 3**n
    period = 2 * 3**(n-1)
    assert pow(2, period, modulus) == 1
    law = Counter()
    for gap in range(1, period+1):
        weight = P * Q0**(gap-1) / (1 - Q0**period)
        inverse = pow(2, -gap, modulus)
        for t, prob in previous.items():
            law[(1 + 3*t) * inverse % modulus] += weight * prob
    assert len(law) == period and sum(law.values()) == 1

    # Condition on just the first trial instead. A failure leaves all
    # n digits to determine, while a success uses one digit immediately.
    for x in law:
        y = 2*x % modulus
        odd = previous[(y-1)//3] if y % 3 == 1 else 0
        assert x % 3 and law[x] == Q0 * law[y] + P * odd
    return law


def series(depth=8, precision=5):
    """Compare the series on cylinders with the actual pruned levels.

    Count roots over a period long enough to specify both the level and
    its class. Weight the counts *before* normalizing. Compare the whole
    distribution in total variation, which bounds each class discrepancy.
    """
    law = {0: Q(1)}  # At precision zero there is just one residue.
    cases = 0
    for n in range(1, precision+1):
        law = next_precision(law, n)
        if n == 1:
            assert law == {1: Q(3, 7), 2: Q(4, 7)}
        for k in range(depth+1):
            digits = max(n, k+1)
            roots = 2 * 3**(digits-1)
            counts = Counter()
            for x in range(3**digits):
                if x % 3:
                    counts[x % 3**n] += len(level(x, k))
            mass = {x: Q0**k * c / roots for x, c in counts.items()}
            assert mass.keys() == law.keys() and sum(mass.values()) == 1
            variation = sum(abs(mass[x] - law[x]) for x in law) / 2
            # At least n ones force the same n digits for the series
            # and every eligible root. Only the other words can differ.
            assert variation <= sum(binomial(k, j) for j in range(n))
            cases += 1
    print(f"Ternary series and level integrals, {cases} distributions through {precision} digits")


def compose(outer, inner):
    """Substitute one truncated power series into another by Horner's rule."""
    assert inner[0] == 0
    result = [Q(0)] * len(inner)
    for c in reversed(outer):
        result = [sum(result[i]*inner[j-i] for i in range(j+1))
                  for j in range(len(inner))]
        result[0] += c
    return result


def from_moments(probs, order):
    """Use M' = K' M for the moment and cumulant generating functions."""
    moments = [sum(p * i**j for i, p in enumerate(probs)) for j in range(order+1)]
    assert moments[0] == 1
    cumulants = [Q(0)]
    for j in range(1, order+1):
        lower = sum(comb(j-1, r-1) * cumulants[r] * moments[j-r] for r in range(1, j))
        cumulants.append(moments[j] - lower)
    return cumulants


def cumulants(depth=20, order=8):
    """Compare two routes to the difference from binomial cumulants.

    Divide the histogram by its total mass first. The quotient at w=0
    is then one, so subtract one before substituting into log(1+z).
    Factorials convert ordinary coefficients in theta to derivatives.
    """
    trial = from_moments([Q0, P], order)
    # The inner series is exp(theta) - 1 and the outer series is log(1+z).
    exponential = [Q(0)] + [Q(1, factorial(j)) for j in range(1, order+1)]
    logarithm = [Q(0)] + [Q((-1)**(j-1), j) for j in range(1, order+1)]
    cases = 0
    for k in range(depth+1):
        baseline = [k * c for c in trial]
        assert baseline == from_moments([binomial(k, i) for i in range(k+1)], order)
        for x in ROOTS:
            counts = Counter(sum(w) for _, w in level(x, k))
            total = sum(counts.values())
            probs = [Q(counts[i], total) for i in range(k+1)]
            series_at_zero = compose(quotient(probs, k, order), exponential)
            assert series_at_zero[0] == 1
            series_at_zero[0] -= 1
            delta = compose(logarithm, series_at_zero)
            predicted = [a + factorial(j) * delta[j] for j, a in enumerate(baseline)]
            assert predicted == from_moments(probs, order)
            cases += order
    print(f"Formal logarithm and moment recurrence, {cases:,} differences through order {order}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all exact checks are enabled.")
    series()
    cumulants()
