"""Finite checks for the optimal Taylor bases and the asymptotic constants."""

from math import factorial, isqrt, lcm, log, log1p, prod


def primes_through(bound):
    return [p for p in range(2, bound + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


def valuation(integer, prime):
    result = 0
    while integer % prime == 0:
        integer //= prime
        result += 1
    return result


def exponent(degree, prime, depth):
    return sum(degree // prime**layer for layer in range(1, depth + 1))


def rising_at(degree, center):
    coefficients = [1]
    for offset in range(degree):
        constant = center + offset
        coefficients = (
            [constant * coefficients[0]]
            + [constant * coefficient + coefficients[j] for j, coefficient in enumerate(coefficients[1:])]
            + [coefficients[-1]]
        )
    return coefficients


def check_bases():
    taylor_checks = 0
    interpolation_checks = 0
    strict_improvements = 0
    for n in (2, 3, 4, 7, 10, 16, 21, 30):
        d_n = lcm(*range(1, n + 1))
        primes = primes_through(n)
        depths = {p: valuation(d_n, p) for p in primes}
        for i in range(3 * n + 10):
            powers = {p: exponent(i, p, depth) for p, depth in depths.items()}
            denominator = prod(p**power for p, power in powers.items())
            quotient, remainder = divmod(i, n)
            old_denominator = factorial(n)**quotient * factorial(remainder)
            assert denominator % old_denominator == 0
            strict_improvements += denominator > old_denominator
            for k in (-2 * n - 1, -n, -5, -1, 0, 3, 2 * n):
                scale = 1
                for coefficient in rising_at(i, k):
                    assert coefficient * scale % denominator == 0
                    scale *= d_n
                    taylor_checks += 1
            for p, depth in depths.items():
                profiles = [
                    sum(min(depth, valuation(abs(k - j), p)) for j in range(i + 1) if j != k)
                    for k in range(i + 1)
                ]
                assert max(profiles) == powers[p]
                interpolation_checks += len(profiles)
    assert strict_improvements > 0
    print(f"Taylor integrality: {taylor_checks:,} coefficients")
    print(f"Interpolation bound: {interpolation_checks:,} denominator profiles")
    print(f"Strict improvements over the original factorial: {strict_improvements}")


def check_confluent_profiles():
    checks = 0
    for n in (4, 6, 10, 16):
        for s in (3, 7, 11):
            for p in primes_through(n + 7):
                depth = valuation(lcm(*range(1, n + 1)), p)
                q = p**depth
                for i in range(s * (n + 1) // 2):
                    poles = [[] for _ in range(q)]
                    for b in range(n + 1):
                        poles[b % q].extend([b] * s)
                    assigned = [poles[k % q][k // q] for k in range(i + 1)]
                    bound = exponent(i, p, depth)
                    for k, b in enumerate(assigned):
                        profile = sum(
                            depth if b == other else valuation(abs(b - other), p)
                            for j, other in enumerate(assigned)
                            if j != k
                        )
                        assert profile <= bound
                        checks += 1
    print(f"Confluent interpolation at pole centers: {checks:,} profiles")


def check_constants():
    gamma = 0.5772156649015328606
    log_2 = log(2)
    rho = gamma + log_2 - 1
    constant = 7 / 2 + 3 * log_2 - gamma
    log_4 = 2 * log_2
    assert abs(constant - (5 / 2 + 2 * log_4 - rho)) < 1e-14

    # The order 1/ell expansion after discarding exponentially small errors.
    for eta in (0.25, 1.0, 4.0):
        ell = 1_000_000
        j = log(ell)
        correction = 4 * j + constant - eta
        base_shift = -2 * j - 2 - log_4
        log_y_shift = -2 * j - log_4 - log1p((base_shift + correction / ell) / ell)
        scaled_rate = ell * (base_shift - log_y_shift + 2) + correction + rho + log_y_shift - 0.5
        assert abs(scaled_rate + eta) < 0.002

    # Numerical cross-check of the real penalty from all paired roots in a row.
    samples = 50_000
    integral = sum(log1p(-((i + 0.5) / samples)**2) for i in range(samples)) / samples
    assert abs(integral - (2 * log_2 - 2)) < 1e-5
    print(f"Third-order constant: {constant:.12f}")


if __name__ == "__main__":
    check_bases()
    check_confluent_profiles()
    check_constants()
