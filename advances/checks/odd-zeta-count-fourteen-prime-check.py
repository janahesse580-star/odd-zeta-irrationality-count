"""Exact count certificate with fourteen Euler conditioning primes."""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
PREVIOUS = run_path(str(HERE / 'odd-zeta-count-thirteen-prime-check.py'))
PRIMES = (*PREVIOUS['CAP_PRIMES'], 43)
CAP, GAMMA, LOWER, UPPER = map(F, ('.4363', '.3472406', '1.72553498', '1.72553519'))


def certify(coefficient_only=False):
    rank = PREVIOUS['CHECKER']
    if coefficient_only:
        constants = rank['counting_constants'](CAP, PRIMES)
        low, high = rank['coefficient_bounds'](GAMMA, constants)
        assert LOWER**3 < low < high < UPPER**3
        print('Coefficient interval', float(low)**(1/3), float(high)**(1/3), flush=True)
        return

    PREVIOUS['EXTENDED']['configure'](PRIMES)
    masses = run_path(str(HERE / 'odd-zeta-count-cap-masses.py'))
    low = PREVIOUS['LOW']
    masses['configure'](low)
    low['OVERLAP']['tail_zero_envelope'] = PREVIOUS['improved_zero']
    rank['rank_certificate'].__globals__['HighTail'] = PREVIOUS['DirectedHighTail']
    rank['certify'](CAP, GAMMA, LOWER, UPPER, primes=PRIMES,
                    refinement_floor=F(1, 10), half_slope_support=True,
                    extra_refinement_floor=F(1, 40), depth_limit=64)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--coefficient-only', action='store_true')
    args = parser.parse_args()
    certify(args.coefficient_only)
