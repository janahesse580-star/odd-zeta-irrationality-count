"""Verify the long exact prefix with the existing common height and all bands 18–40."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT=Path(__file__).parent
EXACT=run_path(str(ROOT/'zeta7-euler-long-inverse-prefix-check.py'))
GEOMETRY=EXACT['GEOMETRY']
OLD=run_path(str(ROOT/'zeta7-euler-five-fourth-common-budget-check.py'))


def combined():
    alpha,lag,rho=F('.0413'),F('.0414'),F('.3336')
    assert 0<alpha<lag and rho+lag==F(3,8) and 2*rho+alpha<1
    # g(alpha) <= alpha(1+log(1+rho/alpha)), below the prior common height.
    exp_lower=[F(1)]
    for j in range(1,10):
        exp_lower.append(exp_lower[-1]*F('2.3')/j)
    assert sum(exp_lower)>1+rho/alpha
    assert alpha*(1+F('2.3'))<F('.137')
    assert F('.137')<F('.15501495')
    assert (1-rho)/alpha>16
    assert alpha*4*F('.69314')>F('.0087')
    OLD['check_workbench_counts']()

    between=F(0)
    for n in range(18,24):
        for a,b,e in GEOMETRY['blocks'](n):
            for l,h,raw,k,*_ in GEOMETRY['scan'](n,e,a,b):
                assert raw-e<=k
                between+=7*(k+1)*(h-l)
    assert between==F(3207,5000)
    width,old,new=EXACT['certificate']()
    base=F(17259017,4675000)
    cap=base+between+new
    assert cap==F(453003188368181579,85038893532450000)
    assert old-new==7*width==F(137336123,3431025000)
    print('Fixed-prefix height cap 0.137; old joint real decay 0.33769')
    print('blocks 18–23',between,'blocks 24–40',new,'same-range saving',7*width)
    print('d/41 up to 3d/8, plus small primes: denominator cap',cap,float(cap))


if __name__=='__main__':
    combined()
