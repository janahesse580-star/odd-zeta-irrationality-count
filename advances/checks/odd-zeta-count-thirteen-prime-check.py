"""Exact odd-zeta count certificate with thirteen cap primes."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
EXTENDED = run_path(str(HERE / "odd-zeta-count-larger-trim-check.py"))
EULER, LOW, CHECKER = (EXTENDED[key] for key in ("EULER", "LOW", "RANK"))
BASE_TAIL = CHECKER["HighTail"]
BASE_ZERO = LOW["OVERLAP"]["tail_zero_envelope"]
PRICE_MESH = 4096
SUM_SCALE = 10**20
CAP_PRIMES = (*EXTENDED['CAP_PRIMES'], 41)
PARAMETERS = ('0.4363', '0.3469728', '1.72553385', '1.72553405')


def cohorts(cap, primes, multiplier):
    grouped = defaultdict(F)
    for active, density, weight in LOW["WEIGHTED"]["masks"](primes):
        point = LOW["endpoint"](active, cap, primes, multiplier)
        grouped[weight*point] += density*point
    return tuple(sorted(grouped.items()))


class Prices:
    def __init__(self, cap, primes):
        self.cap = cap
        lower, upper = EULER["remaining_mean_bounds"]()
        lower_curve, upper_curve = EULER["curves"]()
        full = cohorts(cap, primes, 1)
        shared = cohorts(cap, primes, 2)
        self.full = full
        self.shared = shared
        self.shared_lower = tuple((point*lower,mass) for point,mass in shared)
        self.lower_curve = lower_curve
        self.upper_curve = upper_curve
        self.tail_upper = upper

    @staticmethod
    def sum_primitive(groups, price, suffix, multiplier, upper):
        grid, interval_scale = EULER["GRID"], EULER["ROUND"]
        result = 0
        for scale, mass in reversed(groups):
            if scale<=price:
                break
            n = price.numerator*scale.denominator
            d = price.denominator*scale.numerator
            first_lo, first_hi, mass_lo, mass_hi, inv_lo, inv_hi = suffix[grid*n//d+1]
            if upper:
                value = d*d*first_hi-2*n*d*mass_lo+n*n*inv_hi
            else:
                value = d*d*first_lo-2*n*d*mass_hi+n*n*inv_lo
            if value<=0:
                continue
            numerator = value*scale.numerator*mass.numerator*multiplier.numerator*SUM_SCALE
            denominator = (2*d*d*interval_scale*scale.denominator*mass.denominator
                           *multiplier.denominator)
            whole, remainder = divmod(numerator,denominator)
            result += whole + int(upper and remainder!=0)
        return F(result,SUM_SCALE)

    @lru_cache(None)
    def total(self, price):
        return self.sum_primitive(self.full,price,self.upper_curve,self.tail_upper,True)

    @lru_cache(None)
    def high(self, price):
        return self.sum_primitive(self.shared,price,self.upper_curve,self.tail_upper,True)

    @lru_cache(None)
    def private(self, price):
        deduct = self.sum_primitive(self.shared_lower,price,self.lower_curve,F(1),False)
        result = self.total(price)-deduct
        assert result>=0
        return result

    @lru_cache(None)
    def at_knot(self, knot, private):
        price = self.cap*F(knot,PRICE_MESH)
        return self.private(price) if private else self.high(price)

    def chord(self, price, private):
        coordinate = price*PRICE_MESH/self.cap
        index, remainder = divmod(coordinate.numerator,coordinate.denominator)
        weight = F(remainder,coordinate.denominator)
        lower = self.at_knot(index,private)
        if not weight:
            return lower
        return (1-weight)*lower+weight*self.at_knot(index+1,private)


@lru_cache(None)
def prices_for(cap, primes):
    return Prices(cap,primes)


def improved_zero(cap, primes, gamma, z_lo):
    base = BASE_ZERO(cap,primes,gamma,z_lo)
    prices = prices_for(cap,primes)
    return [(max(intercept,-prices.total(cap*F(i,90))/z_lo),slope)
            for i,(intercept,slope) in enumerate(base)]


class DirectedHighTail(BASE_TAIL):
    @lru_cache(None)
    def excess(self, mu):
        return min(super().excess(mu),prices_for(self.cap,self.primes).chord(mu,False))

    @lru_cache(None)
    def private_excess(self, price):
        return min(super().private_excess(price),prices_for(self.cap,self.primes).chord(price,True))


def certify():
    EXTENDED['configure'](CAP_PRIMES)
    fast_masses = run_path(str(HERE / 'odd-zeta-count-cap-masses.py'))
    fast_masses['configure'](LOW)
    LOW['OVERLAP']['tail_zero_envelope'] = improved_zero
    CHECKER['rank_certificate'].__globals__['HighTail'] = DirectedHighTail
    CHECKER['certify'](*map(F, PARAMETERS), primes=CAP_PRIMES,
                       refinement_floor=F(1, 10), half_slope_support=True,
                       extra_refinement_floor=F(1, 40), depth_limit=64)


if __name__ == '__main__':
    certify()
