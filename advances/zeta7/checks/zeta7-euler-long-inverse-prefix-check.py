"""Certify fixed proportional windows for the long exact inverse prefix."""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from runpy import run_path


OUT=Path(__file__).resolve().parent
GEOMETRY=run_path(str(OUT/'zeta7-euler-eighteen-twenty-three-check.py'))
SIGMA=GEOMETRY['SIGMA']
GAMMA=F('.0413')
WINDOWS={
    24: [('1/25','.0413')],
    25: [('1/26','1/25')],
    26: [('1/27','139/3750')],
    27: [('1/28','5/136')],
    28: [('1/29','5/144')],
    29: [('3/88','1/29'),('1/30','417/12500')],
    30: [('3/92','1/30')],
    32: [('1/33','417/13750')],
    33: [('1/34','5/168')],
    35: [('1/36','139/5000')],
    38: [('1/39','417/16250')],
}


def scan(nu,e,lo,hi):
    edges=[(a,-i) for a in (SIGMA,F('.75'),F(1)) for i in range(nu+1)]
    edges += [(F(0),0),(F(0),1)]
    count=1+int(SIGMA/lo)
    edges += [(SIGMA,-e-i) for i in range(count)] + [(GAMMA,-i) for i in range(count)]
    cuts=sorted({lo,hi}|{F(a-b,j-i) for (a,i),(b,j) in combinations(edges,2)
                        if i!=j and lo<F(a-b,j-i)<hi})
    masks=tuple({
        (sum(1<<i for i in range(nu+1) if (rho+i)%4==0 or any((rho+i)%p==0 for p in (3,5,7))),
         sum(1<<i for i in range(nu+1) if (rho+i)%2==0))
        for rho in range(420)
    })
    result=[]
    before=after=F(0)
    for left,right in zip(cuts,cuts[1:]):
        x=(left+right)/2
        u=SIGMA-e*x
        coords=sorted({F(0),x}|{a+i*x for a,i in edges if 0<a+i*x<x})
        old=new=rawmax=0
        for y in coords[1:-1]+[(a+b)/2 for a,b in zip(coords,coords[1:])]:
            physical=(1<<min(nu+1,1+int((1-y)/x)))-1
            first=(1<<min(nu+1,1+int((SIGMA-y)/x)))-1
            even=(1<<min(nu+1,1+int((F('.75')-y)/x)))-1
            h=max(nu-((mask|first|(even&pa))&physical).bit_count() for mask,pa in masks)
            rawmax=max(rawmax,h)
            if y>u:
                old=max(old,h-1)
                new=max(new,h-1)
                continue
            old=max(old,h)
            latest=y+int((u-y)/x)*x
            new=max(new,h-int(latest<GAMMA))
        assert rawmax-e<=new
        before+=7*(old+1)*(right-left)
        after+=7*(new+1)*(right-left)
        if new>=old:
            continue
        if result and result[-1][1]==left and result[-1][2:]==(old,new):
            result[-1]=(result[-1][0],right,old,new)
        else:
            result.append((left,right,old,new))
    return result,before,after


def certificate(verbose=False):
    width=F(0)
    old_integral=new_integral=F(0)
    for nu in range(24,41):
        rows=[]
        for lo,hi,e in GEOMETRY['blocks'](nu):
            found,before,after=scan(nu,e,lo,hi)
            old_integral+=before
            new_integral+=after
            for a,b,old,new in found:
                assert old==new+1
                width+=b-a
                rows.append((a,b,e,old,new))
        assert [(a,b) for a,b,e,old,new in rows]==[
            (F(a),F(b)) for a,b in WINDOWS.get(nu,())
        ]
        if rows and verbose:
            print(nu,rows,flush=True)
    assert old_integral-new_integral==7*width
    assert width==F(137336123,24017175000)
    assert old_integral==F(2711101713057,2622281952400)
    assert new_integral==F(84515347053742031,85038893532450000)
    return width,old_integral,new_integral


if __name__=='__main__':
    width,old_integral,new_integral=certificate(verbose=True)
    print('total saved window width',width,float(width),flush=True)
    print('prior & new fixed-band sufficient exponents',old_integral,new_integral,
          'saving',7*width,float(7*width),flush=True)
