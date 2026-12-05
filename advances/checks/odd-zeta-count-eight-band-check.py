"""Certify the eight-band denominator density and the final zeta count."""

from fractions import Fraction as F
from math import isqrt


def is_prime(value):
    return value >= 2 and all(value % divisor for divisor in range(2, isqrt(value) + 1))


def floor_scaled(value, scale):
    return value.numerator * scale // value.denominator


def ceil_scaled(value, scale):
    return -floor_scaled(-value, scale)


def log_bounds(value, terms=12):
    u = (value - 1) / (value + 1)
    lower = 2 * sum(u ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
    upper = lower + 2 * u ** (2 * terms + 1) / ((2 * terms + 1) * (1 - u * u))
    return lower, upper


def patterns():
    states = [(F(1), F(1))]
    for prime in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        probability = F(1, prime)
        states = [
            state
            for weight, finite_phi in states
            for state in (
                (weight * (1 - probability), finite_phi),
                (weight * probability, finite_phi * (1 - probability)),
            )
        ]
    assert sum(weight for weight, finite_phi in states) == 1
    return states


def certify_bands():
    prime_scale = 10**12
    tail = F(
        sum(
            ceil_scaled(F(1, prime**2), prime_scale)
            for prime in range(48, 10001)
            if is_prime(prime)
        ),
        prime_scale,
    ) + F(1, 10000)
    certified_tail = F(1, 250)
    assert tail < certified_tail

    weight_lower, weight_upper = log_bounds(F(1000, 501))
    weight_lower /= 2
    weight_upper /= 2
    assert F(345, 1000) < weight_lower <= weight_upper < F(346, 1000)

    states = patterns()
    left_endpoint, max_defect = F(17, 50), F(19, 50)
    planned_counts = [
        F(count, 100000)
        for count in (2832, 2828, 2823, 2806, 2741, 2575, 2467, 2347)
    ]
    total_count = F(0)
    total_size = F(0)
    defect_upper = F(0)

    for index, count in enumerate(planned_counts):
        left = left_endpoint + (1 - left_endpoint) * F(index, 8)
        right = left_endpoint + (1 - left_endpoint) * F(index + 1, 8)
        threshold = max(F(0), 1 - max_defect / right + F(1, 10000))
        lower_mass, upper_defect_mass = F(0), F(0)
        for weight, finite_phi in states:
            if finite_phi < threshold:
                continue
            if finite_phi > threshold:
                survival_lower = max(F(0), 1 - certified_tail / (1 - threshold / finite_phi))
                lower_mass += weight * F(floor_scaled(survival_lower, 10**8), 10**8)
            defect_upper_pattern = min(1 - threshold, 1 - finite_phi + finite_phi * certified_tail)
            upper_defect_mass += weight * F(ceil_scaled(defect_upper_pattern, 10**8), 10**8)

        width = right - left
        center = (right + left) / 2
        assert width * F(345, 1000) * lower_mass > count
        total_count += count
        total_size += count * center
        defect_upper += width * F(346, 1000) * center * upper_defect_mass

    assert total_count == F(21419, 100000)
    assert total_size == F(11282287, 80000000)
    assert defect_upper < (1 - F(103, 125)) * total_size
    return total_count, total_size, defect_upper


def certify_count(total_count, total_size):
    shape = F(9, 2)
    mean = total_size / total_count
    phi_average = F(103, 125)
    alpha = F(37, 50)
    eta_factor = F(7, 20)
    beta = F(711, 2000)
    assert phi_average * mean > 1 - alpha + F(19, 50) * alpha

    decay_lower = F(901287, 500000)
    assert F(11, 4) * log_bounds(F(11, 4))[0] - F(7, 4) * log_bounds(F(7, 4))[1] > decay_lower
    test_degree = shape * total_size * eta_factor
    height = shape * mean / 2 * (1 / (1 - alpha) - phi_average**2) * F(2, 3) * beta**3 / eta_factor
    margin = (1 - test_degree) * decay_lower - 1 - height
    assert margin > F(65, 100000)
    result = alpha * total_count * beta
    assert result == F(563469633, 10000000000)
    return margin, result


if __name__ == "__main__":
    count, size, upper_defect = certify_bands()
    margin, result = certify_count(count, size)
    print(f"Certified eight bands, total count {count}, total size {size}.")
    print(f"Upper defect: {float(upper_defect):.12f}.")
    print(f"Certified exponent margin: {margin}; asymptotic constant: {result}.")
