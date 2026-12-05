"""Use rational arithmetic to certify mixed-grid density and the new constant."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


helpers = run_path(str(Path(__file__).with_name('odd-zeta-count-eight-band-check.py')))
log_bounds = helpers['log_bounds']
is_prime = helpers['is_prime']
floor_scaled = helpers['floor_scaled']
ceil_scaled = helpers['ceil_scaled']


def patterns():
    states = [(F(1), F(1), False)]
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        states = [option for w, phi, has_three in states for option in (
            (w * (1 - F(1, p)), phi, has_three),
            (w / p, phi * (1 - F(1, p)), has_three or p == 3),
        )]
    assert sum(w for w, _, _ in states) == 1
    return states


def intervals():
    bounds = [(F(201, 1000), F(333, 1000), 4, False),
              (F(334, 1000), F(603, 1000), 5, False),
              (F(603, 1000), F(999, 1000), 7, True),
              (F(999, 1000), F(1), 1, False)]
    return [(lower + (upper - lower)*j/count, lower + (upper - lower)*(j+1)/count, three_free)
            for lower, upper, count, three_free in bounds for j in range(count)]


def certify():
    tail = F(sum(ceil_scaled(F(1, q*q), 10**12) for q in range(48, 10001)
                 if is_prime(q)), 10**12) + F(1, 10000)
    assert tail < F(1, 250)
    w_lower, w_upper = (value/2 for value in log_bounds(F(1000, 501), terms=24))
    weights = [1134, 1134, 1134, 1133, 1846, 1843, 1836, 1807, 1746,
               1287, 1283, 1276, 1267, 1255, 1231, 1222, 20]
    states = patterns()
    theta = F(287, 1000)
    k_total, z, private_lower, square_lower = (F(0) for _ in range(4))
    for (left, right, three_free), weight in zip(intervals(), weights):
        k = F(weight, 100000)
        threshold = max(F(0), 1 - theta/right + F(1, 10000))
        density = F(0)
        defect = F(0)
        for probability, phi, has_three in states:
            if (three_free and has_three) or phi < threshold:
                continue
            if phi > threshold:
                lower = probability*max(F(0), 1 - F(1, 250)/(1 - threshold/phi))
                density += F(floor_scaled(lower, 10**12), 10**12)
            upper = probability*min(1 - threshold, 1 - phi + phi/250)
            defect += F(ceil_scaled(upper, 10**12), 10**12)
        width, midpoint = right-left, (right+left)/2
        assert width*w_lower*density > k, (left, right, k, float(width*w_lower*density))
        z_j = k*midpoint
        g_j = max(F(0), z_j - width*midpoint*w_upper*defect)
        k_total += k
        z += z_j
        private_lower += g_j
        square_lower += g_j*g_j/k
    assert k_total == F(11227, 50000)
    alpha, eta_factor, beta = F(29, 40), F(99, 250), F(41, 100)
    assert private_lower/k_total > max(theta, 1-alpha+theta*alpha)
    a = F(9, 2)
    i = (F(11, 4)*log_bounds(F(11, 4), terms=24)[0]
         - F(7, 4)*log_bounds(F(7, 4), terms=24)[1])
    d = a*eta_factor*z
    h = (a/2)*(z/((1-alpha)*k_total) - square_lower/z)*F(2, 3)*beta**3/eta_factor
    assert h > 0 and d < 1 and (1-d)*i-1-h > F(4, 1000)
    coefficient = alpha*k_total*beta
    assert coefficient == F(13348903, 200000000)
    print(f'Certified {len(weights)} bands; K={k_total}, total-size constant={z}.')
    print(f'Degree fraction <= {float(d):.12f}; height fraction <= {float(h):.12f}.')
    print(f'Exponent margin > 0.004; count constant {coefficient} = {float(coefficient):.10f}.')


if __name__ == '__main__':
    certify()
