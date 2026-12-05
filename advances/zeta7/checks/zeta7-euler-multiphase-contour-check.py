"""Exact rational checks for the mixed-phase contour bound."""

from fractions import Fraction as F
from math import factorial


def exp_sum(x, degree):
    return sum((x**j / factorial(j) for j in range(degree+1)), F(0))


def interval_check():
    count = 9600
    for i in range(count):
        a, b = F(i, count), F(i+1, count)
        size_sq = b*b*(1+36*(1-a)**2)
        size_twelfth = size_sq**6
        beta = min(1+size_twelfth, 73*(1-a)*max(1, size_twelfth))
        v = min(a*(1-a), b*(1-b))
        distance_sq = min((1+a)**2, 1 + F(469, 50)*v + 36*v*v)
        size_exponent = 5 if size_sq < 1 else 6
        scaled = 2**51 * size_sq**size_exponent * beta**13 / distance_sq**600
        assert scaled < 1, (i, a, b)
    return count


def tail_bound_for_exp(x, degree):
    first = x**(degree+1) / factorial(degree+1)
    ratio = x / (degree+2)
    assert ratio < 1
    return exp_sum(x, degree) + first / (1-ratio)


def rate_check():
    assert tail_bound_for_exp(F(69, 100), 9) < 2
    assert exp_sum(F(1), 3) > F(5, 2)
    assert exp_sum(F(3), 5) > 14
    assert 51*F(69, 120000) - F(1, 300) - F(12, 12500) > F(25, 1000)
    assert F(25, 1000) - F(3, 2000) > F(23, 1000) > F(37, 3000)


if __name__ == '__main__':
    checked = interval_check()
    rate_check()
    print(f'{checked} exact rational contour intervals and the elementary exponential-rate comparisons.')
