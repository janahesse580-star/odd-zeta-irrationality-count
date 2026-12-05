"""Check constants and actual finite support projections for round 38."""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from math import ceil, floor, prod
from pathlib import Path
from random import Random
from runpy import run_path


PRIMES = (2, 3, 5, 7, 11, 13)
CAP = F(43, 100)
GAMMA = F(3337, 10000)
MODULUS = 998244353


def local_fraction(n):
    return prod((1 - F(1, p) for p in PRIMES if n % p == 0), start=F(1))


def atan_bounds(x):
    lower = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(14))
    return lower, lower + x**29 / 29


def normalization():
    count = weight = F(0)
    for mask in product((False, True), repeat=len(PRIMES)):
        active = prod(p for p, bit in zip(PRIMES, mask) if bit)
        density = prod(F(1, p) if bit else 1-F(1, p) for p, bit in zip(PRIMES, mask))
        local = local_fraction(active)
        endpoint = min(F(1), CAP/local)
        count += density * endpoint
        weight += density * local * endpoint**2
    weight /= prod(1-F(1, p*p) for p in PRIMES)
    a, b = atan_bounds(F(1, 5)), atan_bounds(F(1, 239))
    pi_lower, pi_upper = 16*a[0]-4*b[1], 16*a[1]-4*b[0]
    z_lower, z_upper = 3*weight/pi_upper**2, 3*weight/pi_lower**2
    z_cut = F(floor(10**12*z_lower), 10**12)
    gap = z_lower-z_cut
    assert count == F(59646467, 80080000)
    assert weight == F(7139717869243, 14863564800000)
    assert count-GAMMA < CAP
    assert z_cut > GAMMA*(CAP+F(1, 200))
    assert z_lower > z_cut
    assert F(1, 3) < GAMMA
    assert GAMMA/2+F(1, 13) < GAMMA
    assert 4/GAMMA+1 < 13 and F(91, 20000) < F(1, 200)
    p_cut = floor(80000*CAP*GAMMA/gap) + 1
    assert p_cut > 80000*CAP*GAMMA/gap
    print(f"K*={count}, z_factor={weight}, z_minus={z_cut}")
    print(f"Z* in ({float(z_lower):.16g}, {float(z_upper):.16g}), "
          f"rational gap>{float(gap):.10g}, p_cut={p_cut}")
    return z_cut, F(ceil(10**12*3/pi_lower**2), 10**12)


def reduce_row(row, basis):
    for pivot, other in sorted(basis.items()):
        if row[pivot]:
            multiple = row[pivot]
            row = [(a-multiple*b) % MODULUS for a, b in zip(row, other)]
    return row


def row_basis(rows):
    basis = {}
    for row in rows:
        row = reduce_row(row, basis)
        pivot = next((i for i, value in enumerate(row) if value), None)
        if pivot is not None:
            factor = pow(row[pivot], -1, MODULUS)
            basis[pivot] = [(factor*value) % MODULUS for value in row]
    return basis


def finite_support():
    samples = 0
    rng = Random(7337)
    for bound in (72, 120):
        scales = tuple(m for m in range(2, bound+1) if m*local_fraction(m) <= CAP*bound)
        length = floor(GAMMA*bound)
        r = len(scales)-length
        for flavor in ("low", "mixed", "high"):
            shifts = list(range(3, 3+2*r, 2))
            if flavor == "mixed":
                shifts = [i+6*bound*(j%2) for j, i in enumerate(shifts)]
            elif flavor == "high":
                shifts = [i+6*bound for i in shifts]
            base = row_basis([[(pow(m, i, MODULUS)-1) % MODULUS for m in scales]
                              for i in shifts])
            assert len(base) == r
            projected = {d: reduce_row([int(m%d == 0) for m in scales], base)
                         for d in scales}
            for p in (13, 17, 23):
                own = [d for d in scales if d%p == 0]
                assert own
                for v in (1, 2, 3):
                    cutoff = ceil(2*(v+1)/GAMMA)
                    high = [d for d in scales if d > cutoff and d%p]
                    assert len(high) >= v+1
                    for _ in range(9):
                        chosen = own + rng.sample(high, v+1)
                        used = {m for m in scales if any(m%d == 0 for d in chosen)}
                        assert len(used) <= length
                        assert len(row_basis([projected[d] for d in chosen])) == len(chosen)
                        samples += 1
    print(f"Verified {samples} finite high/own projected ranks over F_{MODULUS}.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="rerun the original normalized rank covering")
    args = parser.parse_args()
    z_cut, total_upper = normalization()
    finite_support()
    if args.full:
        checks = Path(__file__).resolve().parent
        old = run_path(str(checks / "odd-zeta-count-smooth-private-check.py"))
        old["LOW"]["private_envelope"] = old["private_envelope"]
        old["CHECKER"]["rank_certificate"](
            CAP, PRIMES, GAMMA, z_cut, total_upper, 80, refinement_floor=F(1, 10)
        )


if __name__ == "__main__":
    main()
