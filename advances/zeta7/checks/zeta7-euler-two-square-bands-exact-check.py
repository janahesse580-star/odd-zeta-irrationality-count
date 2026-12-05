"""Exact modular valuations on one rational head repaired at two squared primes."""

from math import comb
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
LOCAL = run_path(str(ROOT / 'zeta7-euler-pure-six-seven-nine-next-check.py'))
BASE = LOCAL['PARENT']['BASE']


def verify():
    d,p,r,lag,size = 5005,2503,1536,270,70
    R = r+lag+size-1
    seven,eight = 691,587
    deleted = LOCAL['FOUR']['separated_roots'](d,p)
    masked = {j for j in deleted if p<j<=p+R}
    shifts = BASE['coefficients'](r,p,masked)
    low = [sum(shifts[k]*comb(r+j-k-1,j-k) for k in range(j+1))
           for j in range(len(masked)+1)]
    assert len(low)<=lag and LOCAL['COEFFS'](r,low)==shifts
    low += [0]*(lag-len(low))

    retained,seven_seed,seven_after,_ = LOCAL['repair_polynomials'](
        d,p,seven,2,r,lag,size,'7',low)
    other_retained,eight_seed,eight_after,_ = LOCAL['repair_polynomials'](
        d,p,eight,2,r,lag,size,'8u',low)
    assert retained==other_retained

    def crt(left,right):
        combined = low[:]
        product = seven**2*eight**2
        for a,b in zip(left[lag:],right[lag:],strict=True):
            assert a%(p*p)==b%(p*p)==0
            a,b = a//(p*p),b//(p*p)
            value = a+seven**2*((b-a)*pow(seven**2,-1,eight**2)%eight**2)
            combined.append(p*p*((value+product//2)%product-product//2))
        assert all((c-a)%seven**2==0 and (c-b)%eight**2==0
                   for c,a,b in zip(combined,left,right,strict=True))
        return combined

    seed = crt(seven_seed,eight_seed)
    after = crt(seven_after,eight_after)
    for prime in (seven,eight):
        measure = LOCAL['full_head_valuator'](retained,prime,d//prime,r,R)
        depths = measure(seed),measure(after)
        assert depths[0]==21 and depths[1] in (14,'<=13')
        print(f'd={d}, q={prime}: exact joint head depths {depths}',flush=True)


if __name__=='__main__':
    verify()
