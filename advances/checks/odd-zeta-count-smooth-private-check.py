"""Exact all-shared/private budget from complete smooth components."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor, prod
from pathlib import Path
from runpy import run_path


HERE=Path(__file__).resolve().parent
FOUR=run_path(str(HERE/"odd-zeta-count-four-scale-check.py"))
CHECKER, LOW, TRIM, PRIMES=(FOUR[k] for k in ("CHECKER","LOW","TRIM","PRIMES"))
MASKS=LOW["WEIGHTED"]["masks"]
ENDPOINT=LOW["endpoint"]
HINGE=LOW["JOINT"]["hinge_integral"]
SMOOTH=LOW["OVERLAP"]["small_smooth_numbers"]
CORE=(2,3)
CORE_FLOOR=F(1,20)
START=F(1,5)
THRESHOLDS=range(35,61)


def totient(m):
    return int(m*prod(1-F(1,p) for p in CORE if m%p==0))


@lru_cache(None)
def discount_hinges(columns):
    """Express the exact local discount for lambda=1 in signed hinges."""
    row_weights=tuple(totient(d) for d in columns)
    supports=tuple(sum(1<<j for j,m in enumerate(columns) if m%d==0) for d in columns)
    length=len(columns)
    private=tuple(w for w,s in zip(row_weights,supports) if s.bit_count()==1)
    shared=sum(w for w,s in zip(row_weights,supports) if s.bit_count()>1)
    best=[0]*(length+1)
    for active in range(1<<length):
        zero=length-active.bit_count()
        weight=sum(w for w,s in zip(row_weights,supports) if (s&active).bit_count()!=1)
        best[zero]=max(best[zero],weight)
    switches={F(0),*(F(1,w) for w in private)}
    for i,a in enumerate(best):
        for j in range(i+1,length+1):
            b=best[j]
            if b>a:
                switches.add(F(j-i,b-a))
    cuts=sorted(switches)
    old_slope=0
    out=[]
    assert best[0]==shared
    for left,right in zip(cuts,cuts[1:]+[cuts[-1]+1]):
        mid=(left+right)/2
        active=max(range(length+1),key=lambda i:best[i]*mid-i)
        base_slope=shared+sum(w for w in private if w*mid>1)
        slope=base_slope-best[active]
        if slope!=old_slope:
            out.append((left,slope-old_slope))
        old_slope=slope
    assert old_slope==0
    for x in cuts+[cuts[-1]+1]:
        exact=shared*x+sum(max(F(0),w*x-1) for w in private)-max(a*x-i for i,a in enumerate(best))
        reconstructed=sum(g*max(F(0),x-r) for r,g in out)
        assert exact==reconstructed>=0
    return tuple(out)


def internal_intervals(cap,primes):
    core_density=prod(1-F(1,p) for p in CORE)
    multipliers=SMOOTH(int(1/CORE_FLOOR),CORE)
    groups=defaultdict(F)
    extra=tuple(p for p in TRIM if p not in CORE)
    for active,density,factor in MASKS(extra):
        top={m:ENDPOINT(active,cap,primes,m) for m in multipliers}
        bottom={m:START/m for m in multipliers}
        cuts=sorted(q for q in {CORE_FLOOR,F(1),*top.values(),*bottom.values()}
                    if CORE_FLOOR<=q<=1)
        for left,right in zip(cuts,cuts[1:]):
            t=(left+right)/2
            columns=tuple(m for m in multipliers if bottom[m]<t<=top[m])
            hinges=discount_hinges(columns)
            if hinges:
                groups[(factor,left,right,hinges)]+=density*core_density
    return tuple((density,*key) for key,density in groups.items())


def exterior_intervals(active,left,right):
    """Fixed-mask density ratio for core-free part below CORE_FLOOR B."""
    if left>=right:
        return
    support={p for p in CORE if p in active}
    mask_density=prod(F(1,p) if p in support else 1-F(1,p) for p in CORE)
    core_density=prod(1-F(1,p) for p in CORE)
    exact=[(m*CORE_FLOOR,core_density/(m*mask_density))
           for m in SMOOTH(int(right/CORE_FLOOR),CORE)
           if {p for p in CORE if m%p==0}==support]
    cuts=sorted({left,right,*[x for x,_ in exact if left<x<right]})
    for lo,hi in zip(cuts,cuts[1:]):
        ratio=1-sum(density for x,density in exact if x<=lo)
        assert 0<=ratio<=1
        if ratio:
            yield lo,hi,ratio


def nonlinear_rows(cap,primes):
    for active,density,weight in MASKS(TRIM):
        end=ENDPOINT(active,cap,primes)
        shared=ENDPOINT(active,cap,primes,2)
        triple=ENDPOINT(active,cap,primes,3)
        alpha=2 if 2 in active else 1
        top=min(F(1,3),shared)
        split=max(F(1,4),min(top,triple))
        bands=[(F(1,3),shared,alpha*weight,1),
               (F(1,4),split,alpha*weight,alpha),
               (split,top,alpha*weight,1)]
        if 2 not in active and 3 not in active:
            bands.append((F(1,5),F(1,4),weight,1))
        exterior=tuple((lo,hi,ratio,w,lam_factor)
                       for left,right,w,lam_factor in bands
                       for lo,hi,ratio in exterior_intervals(active,left,right))
        yield density,weight,end,shared,exterior


@lru_cache(None)
def exact_costs(cap,primes):
    assert set(CORE)<=set(primes)<=set(TRIM) and cap>=F(1,4)
    tail=[p for p in LOW["BASE"]["BASE"]["odd_primes"](997) if p not in TRIM]
    mean=prod(1-F(1,p*p) for p in tail)
    second=prod(1-F(2,p*p)+F(1,p**3) for p in tail)
    scale=10**12
    lo,hi=F(floor(mean*scale),scale),F(ceil(mean*scale),scale)
    m2=F(ceil(second*scale),scale)
    full=LOW["JOINT"]["tail_mean_lower"](TRIM)
    exterior=list(nonlinear_rows(cap,primes))
    interior=internal_intervals(cap,primes)
    print("Smooth component interval types",len(interior),"patterns",discount_hinges.cache_info().currsize,flush=True)
    costs=[None]*91
    for index in THRESHOLDS:
        lam=cap*F(index,90)
        plain=outside=inside=F(0)
        for density,w,end,shared,bands in exterior:
            top,bottom=w*end,w*shared
            if top>lam:
                value=(top-lam)**2/(2*w)
                derivative=(top**2-lam**2)/(2*w)
                remainder=(top+lam)**2/(8*w)
                coeff=derivative-2*remainder
                bound=hi if coeff>=0 else lo
                quadratic=value-derivative+remainder+coeff*bound+remainder*m2
                shared_lower=max(F(0),bottom*lo-lam)**2/(2*w*lo)
                plain+=density*(min(value*hi,quadratic)-shared_lower)
            for left,right,ratio,weight,lam_factor in bands:
                start=lam_factor*lam
                if weight*right>start:
                    lower=HINGE(weight*full,start,left,right)
                    upper=HINGE(weight,start+lam,left,right)
                    outside+=density*ratio*max(F(0),lower-upper)
        if lam:
            for density,w,left,right,hinges in interior:
                if w*right<=lam*hinges[0][0]:
                    continue
                credit=sum(g*HINGE(w*(full if g>0 else 1),r*lam,left,right)
                           for r,g in hinges if w*right>r*lam)
                inside+=density*max(F(0),credit)
        cost=plain-outside-inside
        assert cost>=0
        costs[index]=cost
    return tuple(costs)


@lru_cache(None)
def original_costs(cap,primes):
    lines=FOUR["private_envelope"](cap,primes,F(0),F(1))
    assert all(slope==1 for _,slope in lines)
    return tuple(-intercept for intercept,_ in lines)


def private_envelope(cap,primes,gamma,z_lo):
    baseline=original_costs(cap,primes)
    costs=exact_costs(cap,primes)
    improvements=[max(F(0),old-cost) if cost is not None else F(0)
                  for old,cost in zip(baseline,costs)]
    print("Improved private thresholds",sum(g>0 for g in improvements),
          "largest gain",float(max(improvements)),flush=True)
    lines=[(-(old-gain)/z_lo,1-gamma*cap*F(i,90)/z_lo)
           for i,(old,gain) in enumerate(zip(baseline,improvements))]
    assert lines[-1][0]==0 and all(slope>0 for _,slope in lines)
    return lines


def main():
    LOW["private_envelope"]=private_envelope
    CHECKER["certify"](F(43,100),F(3337,10000),F("1.72534339"),F("1.72534358"),
                       primes=PRIMES,refinement_floor=F(1,10))


if __name__=="__main__":
    main()
