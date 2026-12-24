"""Rational check of the scalar margin in Garcia-Labiad, Lemma 3.1.

Use Leen, Lemma 2.4 and Corollary 4.1. On [1,c] the quantity
k = ((t-1)/t)^(27/25) increases and its entropy envelope decreases.
Left rectangles therefore give an upper sum. This checks the numerical
input only. It assumes the analytic envelope and averaging inequalities.
"""

from fractions import Fraction


def log_bounds(x):
    """Enclose log x for x >= 1 by truncating the atanh series.

    After the first 32 terms, replace each remaining odd denominator
    by 65 and sum the resulting geometric progression.
    """
    if x < 1:
        raise ValueError("the series bounds require x >= 1")
    z = (x - 1) / (x + 1)
    square = z * z
    term = 2 * z
    low = 0
    for j in range(1, 65, 2):
        low += term / j
        term *= square
    return low, low + term / (65 * (1 - square))


def floor_bias(t):
    """Round sqrt(k) down to a multiple of 2^-24 using integer powers."""
    ratio = (t - 1) / t
    lo, hi = 0, 1 << 24
    target = (ratio.numerator ** 27) << (24 * 50)
    divisor = ratio.denominator ** 27
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 50 * divisor <= target:
            lo = mid
        else:
            hi = mid
    return Fraction(lo, 1 << 24)


def upper_entropy(u):
    """Evaluate the decreasing envelope at a lower bound for sqrt(k)."""
    if 2 * u <= 1:
        return LOG3[1] - Fraction(4, 3) * LOG2[0] * u * u
    x, y = (1 + 2 * u) / 3, (1 - u) / 3
    return x * log_bounds(1 / x)[1] + 2 * y * log_bounds(1 / y)[1]


LOG2 = log_bounds(Fraction(2))
LOG3 = log_bounds(Fraction(3))


def check():
    c = Fraction(2019, 800)
    if c * LOG3[0] <= 4 * LOG2[1]:
        raise ArithmeticError("the decoding interval is too short")
    count = 4096
    step = (c - 1) / count
    scale = 10 ** 10
    total = 0
    for j in range(count):
        value = upper_entropy(floor_bias(1 + j * step)) * scale
        # Round up before summing to keep a common denominator.
        total += -(-value.numerator // value.denominator)
    upper = total * step / scale
    lower = 4 * log_bounds(Fraction(4, 3))[0]
    if lower - upper <= Fraction(6, 10000):
        raise ArithmeticError("the required strict margin was not certified")
    print(f"Integral <= {upper}, entropy gap exceeds 6/10000.")


if __name__ == "__main__":
    check()
