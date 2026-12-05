"""Rational constants and a full joint Euler head using five prime bands."""

from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).parent
BETA = run_path(str(HERE / 'zeta7-euler-pure-six-beta-jet-check.py'))
LOW = run_path(str(HERE / 'zeta7-euler-pure-six-five-six-check.py'))
BASE, TRIPLE, FIELD = LOW['BASE'], LOW['TRIPLE'], LOW['FIELD']
COEFFS = LOW['COEFFS']


def constants():
    lam, rho, height = F(83, 2000), F(667, 2000), F(309, 2000)
    sigma = F(3, 8)
    assert lam + rho == sigma and rho > F(1, 3)

    def exp_upper(x):
        last = 24
        return sum(x**i / factorial(i) for i in range(last)) + (
            x**last / factorial(last) / (1 - x / (last + 1)))

    a, log_lower = 1 - sigma, F(277, 100)
    z = lam / a
    assert exp_upper(log_lower) < (1 - rho) / lam
    assert lam * log_lower + a * (z - z*z/2) > height
    BETA['PRIOR']['envelope_bounds'](a, rho, F(616094, 10**6), F(616095, 10**6),
                                     20000, 14214)
    assert exp_upper(F(34657, 50000)) < 2
    assert F(7107, 10000) * F(34657, 50000) - height > F(338, 1000)

    # The low-band window checks are piecewise affine. Include all crossing points.
    for x in (F(1745, 10000), F(187, 1000), F(188, 1000), F(199, 1000)):
        t = F(157, 1000) if x < F(188, 1000) else F(9, 16) - 2*x
        assert lam < t < sigma - x and rho > x
    for x in (F(157, 1000), F(166, 1000), (1-lam)/6,
              (F(1, 2)-lam)/3, F(1, 6)):
        if F(157, 1000) <= x <= F(166, 1000):
            assert max(lam, 1-6*x, F(1, 2)-3*x) < sigma-2*x and rho > 2*x
    for x in (F(145, 1000), F(156, 1000)):
        t = (F(1, 2)-3*x+sigma-2*x)/2
        assert lam < t < sigma-2*x and rho > 2*x
    BETA['PRIOR']['rate_certificates']()
    LOW['windows']()

    widths = (F(60, 1000), F(27, 1000), F(24, 1000), F(435, 10000))
    assert sum(widths) == height
    old = F(1862, 1000) + 21*(F(1, 5)-F(1, 7)) - 7*(F(174, 1000)-F(1, 6))
    new = old + 7*((F(348, 1000)-rho) + (F(174, 1000)-rho/2) - widths[-1])
    assert (old, new, old-new) == (F(1129, 375), F(34301, 12000), F(609, 4000))
    d0 = 13_000_000_000
    assert F(5, 8)*d0 >= 8_000_000_000
    assert d0 > 100_000**2 and d0**2 > 5_000_000**3
    assert F(27, 10)**24 > d0 and exp_upper(F(1, 2)) < 2
    powers_bound = F(24, 100_000) + F(2*24**2, 5_000_000)
    assert powers_bound < F(1, 2000)
    assert (3*F(348, 1000)-1)/6 - F(3, 2*840) - powers_bound > 0
    print(f'Exact height, rate and joint cap: {height}, 0.338, {new}', flush=True)


def local_condition(d, p, q, r, L, R, kept, deleted):
    block = d // q
    if block == 2:
        cols, values, _ = BETA['upper_equations'](d, q, L, r, R, kept, deleted)
        return cols, lambda P: values(COEFFS(r, P))
    if block == 3:
        columns, _, _ = BETA['BLOCK']['column_form'](d, r, q, R, L, kept, deleted)
        return columns, lambda P: TRIPLE['triple_formula'](d, r, None, q, P, kept, deleted)[2]
    if block == 4:
        return BETA['four_equation'](d, q, L, r, R, kept, deleted)
    e = block - 4
    _, _, nodes = LOW['geometry'](d, p, q, R, e)
    seed = [1] + [0] * (R - r)
    shapes = tuple(LOW['coordinates'](nodes, COEFFS(r-e*q, seed), q, e))
    assert shapes

    def values(P):
        return tuple(LOW['coordinates'](nodes, COEFFS(r-e*q, P), q, e)[k] for k in shapes)

    columns = [values([0]*j + [1] + [0]*(R-r-j)) for j in range(L, R-r+1)]
    return columns, values


def finite_case():
    d, p, r, L, H = 453, 227, 134, 15, 20
    R = r+L+H-1
    deleted = LOW['FOUR']['separated_roots'](d, p)
    kept = [j for j in range(1, d+1) if j not in deleted]
    masks = {j for j in deleted if p < j <= p+R}
    shifts = BASE['coefficients'](r, p, masks)
    P = [sum(shifts[k]*comb(r+j-k-1, j-k) for k in range(j+1))
         for j in range(len(masks)+1)] + [0]*(L+H-len(masks)-1)
    assert COEFFS(r, P) == shifts + [0]*(R+1-len(shifts))
    data = {}
    for n, q in enumerate((157, 127, 101, 79, 67), 2):
        assert d//q == n
        columns, values = local_condition(d, p, q, r, L, R, kept, deleted)
        initial = values(P)
        assert any(initial)
        rows = [[col[i] for col in columns] + [-x] for i, x in enumerate(initial)]
        data[n] = (q, values, TRIPLE['solve'](rows, q, H))
    return d,p,r,L,H,deleted,P,data


def exact_joint():
    d,p,r,L,H,deleted,seed,data = finite_case()
    mod = p*p*prod(q for q, _, _ in data.values())
    after = seed.copy()
    for q, values, local in data.values():
        factor = mod//q
        for j, digit in enumerate(local, L):
            after[j] = (after[j] + digit*factor*pow(factor,-1,q)) % mod
    assert all((c-s) % (p*p) == 0 for c, s in zip(after[L:], seed[L:]))
    assert all(not any(values(after)) for _, values, _ in data.values())
    print('Finite joint instance:', d,p,r,L,H,[q for q, _, _ in data.values()],flush=True)
    before = BASE['exact_head'](d, r, FIELD, deleted, COEFFS(r, seed))
    head = BASE['exact_head'](d, r, FIELD, deleted, COEFFS(r, after))
    assert BASE['residue'](p**7*head,p) == p-1
    for n, (q, _, _) in data.items():
        depths = tuple(-TRIPLE['valuation'](x,q) for x in (before,head))
        assert depths == ((14, 7) if n <= 3 else (21, 14))
        print(n, q, depths, flush=True)


if __name__ == '__main__':
    constants()
    exact_joint()
