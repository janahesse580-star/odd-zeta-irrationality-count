"""Exact count certificate with fifteen Euler conditioning primes."""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
PREVIOUS = run_path(str(HERE / 'odd-zeta-count-fourteen-prime-check.py'))
COMMON = PREVIOUS['PREVIOUS']
PRIMES = (*PREVIOUS['PRIMES'], 47)
CAP = PREVIOUS['CAP']
GAMMA, LOWER, UPPER = map(F, ('.34746519', '1.72553601', '1.72553622'))


def certify(coefficient_only=False):
    rank = COMMON['CHECKER']
    if coefficient_only:
        constants = rank['counting_constants'](CAP, PRIMES)
        low, high = rank['coefficient_bounds'](GAMMA, constants)
        assert LOWER**3 < low < high < UPPER**3
        print('Coefficient interval', float(low)**(1/3), float(high)**(1/3), flush=True)
        return

    COMMON['EXTENDED']['configure'](PRIMES)
    masses = run_path(str(HERE / 'odd-zeta-count-cap-masses.py'))
    low = COMMON['LOW']
    masses['configure'](low)
    low['OVERLAP']['tail_zero_envelope'] = COMMON['improved_zero']
    rank['rank_certificate'].__globals__['HighTail'] = COMMON['DirectedHighTail']
    rank['certify'](CAP, GAMMA, LOWER, UPPER, primes=PRIMES,
                    refinement_floor=F(1, 10), half_slope_support=True,
                    extra_refinement_floor=F(1, 40), depth_limit=64)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--coefficient-only', action='store_true')
    args = parser.parse_args()
    certify(args.coefficient_only)
