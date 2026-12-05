"""High-precision checks of the scalar optimization and its expansion."""

from decimal import Decimal, localcontext


def closed_bound(ell, r):
    low = r + 3
    high = ell + 5
    for _ in range(440):
        y = (low + high) / 2
        bound = y + 1 / y - r - 3
        if y + (4 * y * bound).ln() < ell + r + 1:
            low = y
        else:
            high = y
    y = (low + high) / 2
    return y, y + 1 / y - r - 3


def rate(d, x, ell, r):
    return d + 1 + r * x - (1 - x) * (ell + (x / (4 * d)).ln())


def check_closed_bound():
    with localcontext() as ctx:
        ctx.prec = 160
        gamma = Decimal("0.5772156649015328606065120900824024310421593359399")
        log_2 = Decimal(2).ln()
        log_4 = 2 * log_2
        r = gamma + log_2 - Decimal("1.5")
        t_0 = r + 3
        for ell in map(Decimal, (35, 50, 125, 400, 900)):
            j = ell.ln()
            y, d = closed_bound(ell, r)
            x = 1 / y
            assert abs(rate(d, x, ell, r)) < Decimal("1e-123")
            slope = r + ell + (x / (4 * d)).ln() + 1 - 1 / x
            assert abs(slope) < Decimal("1e-123")
            for scale in (Decimal("0.75"), Decimal("1.25")):
                assert rate(d, scale * x, ell, r) > 0

            shift = (-ell / 5).exp()
            assert rate(d - shift, x, ell, r) < -shift
            a_0 = r + 1 - log_4 - 2 * j
            d3 = ell - 2 * j - 2 - log_4 + (4 * j + Decimal("3.5") + 3 * log_2 - gamma) / ell
            fourth = (a_0**2 + (a_0 - t_0)**2) / 2 + 3 * a_0 - 2 * t_0 - 1
            d4 = d3 + fourth / ell**2
            assert abs(d - d4) < abs(d - d3)
            scaled_error = (d - d4) * (ell / j)**3
            assert abs(scaled_error) < 20
            print(f"ell={ell:4.0f}, D*={d:.10f}, scaled fourth-order error={scaled_error:.5f}")


if __name__ == "__main__":
    check_closed_bound()
