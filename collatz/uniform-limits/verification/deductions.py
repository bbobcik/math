"""Finite checks for the written deductions in §§5.2, 6.6 and B.1.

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
        odd = previous.get((y-1)//3, 0) if y % 3 == 1 else 0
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


def class_integrals():
    """Solve for the two cylinder integrals, using only rational numbers.

    At precision n the unknowns u satisfy u(a) = q u(2a) + r(a).
    Doubling returns after 2*3^(n-1) steps. Unroll the equation once
    around the orbit and divide by 1 - q^period. For the signed moment
    the inhomogeneous term also uses the mass at the current precision.
    """
    mass, signed = {0: Q(1)}, {0: Q(0)}
    for n in range(1, 4):
        modulus, period = 3**n, 2 * 3**(n-1)
        units = [a for a in range(modulus) if a % 3]

        def solve(rhs):
            result = {}
            for a in units:
                b, total = a, Q(0)
                for j in range(period):
                    total += Q0**j * rhs[b]
                    b = 2*b % modulus
                assert b == a
                result[a] = total / (1 - Q0**period)
            return result

        # The odd preimage loses one ternary digit. When n=1 it
        # covers all units. At greater precision it may be a nonunit,
        # in which case both integrals on this branch vanish.
        odd = {a: (2*a-1)//3 % (modulus//3) for a in units if a % 3 == 2}
        source = {a: P * mass.get(odd.get(a), 0) for a in units}
        current = solve(source)
        assert current == next_precision(mass, n)
        rhs = {a: -P * Q0 * current[2*a % modulus] + Q0 * source[a]
               + P * signed.get(odd.get(a), 0) for a in units}
        moment = solve(rhs)
        assert sum(current.values()) == 1 and sum(moment.values()) == 0
        for a in mass:
            # Finer integrals must add back to the parent, including
            # the full group at the very first step.
            lifts = [b for b in units if b % (modulus//3) == a]
            assert sum(current[b] for b in lifts) == mass[a]
            assert sum(moment[b] for b in lifts) == signed[a]

        means = {a: moment[a] / current[a] for a in units}
        if n == 1:
            assert moment == {1: Q(-3, 49), 2: Q(3, 49)}
            assert means == {1: Q(-1, 7), 2: Q(3, 28)}
        if n == 2:
            assert period * min(current.values()) == Q(1944, 3367)
            assert period * max(current.values()) == Q(4608, 3367)
            assert means[7] == Q(-7741, 13468)
        if n == 3:
            assert means[25] == Q(-142152552859515501, 188022759297470188)
            assert means[25] < Q(-756, 1000)
            assert means[26] > Q(447, 1000)
        low, high = min(means, key=means.get), max(means, key=means.get)
        print(f"Mod {modulus}: least weighted shift {means[low]} at {low}, "
              f"greatest {means[high]} at {high}")
        mass, signed = current, moment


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
    class_integrals()
    cumulants()
