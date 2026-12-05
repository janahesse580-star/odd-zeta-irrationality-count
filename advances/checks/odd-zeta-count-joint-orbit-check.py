"""Exact coefficient certificate with paired and tripled orbit losses."""

from fractions import Fraction as F
from math import floor, prod
from pathlib import Path
from runpy import run_path


OVERLAP = run_path(str(Path(__file__).with_name("odd-zeta-count-overlap-support-check.py")))
PREVIOUS, WEIGHTED, BASE = OVERLAP["PREVIOUS"], OVERLAP["WEIGHTED"], OVERLAP["BASE"]
CAP_PRIMES = (2, 3, 5, 7, 11)


def tail_mean_lower(primes):
    arctan = BASE["LIMIT"]["arctan_bounds"]
    pi_upper = 16*arctan(F(1,5))[1] - 4*arctan(F(1,239))[0]
    finite_factor = prod(1-F(1,p*p) for p in primes)
    scale = 10**12
    return F(floor(scale*6/(pi_upper**2*finite_factor)),scale)


def hinge_integral(weight, threshold, left, right):
    return (max(F(0),weight*right-threshold)**2
            -max(F(0),weight*left-threshold)**2)/(2*weight)


def savings_for_threshold(rows, threshold, tail_mean):
    def integral(weight, start, left, right):
        positive = hinge_integral(weight*tail_mean, start, left, right)
        saturation = hinge_integral(weight, start+threshold, left, right)
        return max(F(0), positive-saturation)

    saving = F(0)
    for density, weight, parity_ratio, split in rows:
        pair_weight = parity_ratio*weight
        saving += density * integral(pair_weight, threshold, F(1,3), F(1,2))
        saving += density * integral(pair_weight, parity_ratio*threshold, F(1,4), split)
        saving += density * integral(pair_weight, threshold, split, F(1,3))
    return saving


def joint_private_envelope(cap, primes, gamma, z_lo):
    assert cap >= F(1,2) and 2 in primes
    trim_primes = WEIGHTED["TRIM_PRIMES"]
    tail_mean = tail_mean_lower(trim_primes)
    rows = []
    for active, density, weight in WEIGHTED["masks"](trim_primes):
        ratio = 2 if 2 in active else 1
        endpoint = WEIGHTED["cap_length"](set(active) | {3},cap,primes)/3
        split = max(F(1,4), endpoint)
        assert split <= F(1,3)
        rows.append((density,weight,ratio,split))
    previous = OVERLAP["private_envelope"](cap,primes,gamma,z_lo)
    lines = [(intercept+savings_for_threshold(rows,cap*F(i,90),tail_mean)/z_lo,slope)
             for i,(intercept,slope) in enumerate(previous)]
    assert lines[-1][0] == 0 and all(intercept <= 0 and slope > 0 for intercept,slope in lines)
    return lines


def certify(cap, gamma, lower, upper):
    PREVIOUS["certify"](cap,CAP_PRIMES,gamma,lower,upper,
                        zero_envelope=OVERLAP["tail_zero_envelope"],
                        private_envelope=joint_private_envelope,
                        support_costs=OVERLAP["support_costs"],
                        support_low_moments=OVERLAP["support_low_moments"])


if __name__ == "__main__":
    certify(F(51,100), F(35557,100000), F(17119925,10**7), F(17119928,10**7))
