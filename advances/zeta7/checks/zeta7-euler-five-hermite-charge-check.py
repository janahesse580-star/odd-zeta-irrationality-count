"""Certify the upper five-block Hermite rank and digit-charge profiles."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm
from pathlib import Path
from runpy import run_path


OUT=Path(__file__).resolve().parent
FOUR=run_path(str(OUT/'zeta7-euler-four-hermite-charge-check.py'))
WIDE,PAIR,SHAPES=(FOUR[n] for n in ('WIDE','PAIR','SHAPES'))
MOD=(1<<61)-1
ZERO=(F(0),)*3
V_LO=(F('.188'),F('.199'))


def pshape(mode):
    P=SHAPES['integer_shape'](mode)+[(0,0)]*6
    return tuple(F(x) for pair in P[1:6] for x in pair)[::-1]


def modes():
    phases={1:(0,4),2:(3,5),3:(2,4),4:(0,4)}
    truncated={i:tuple(j for j in range(5) if j!=i) for i in phases}
    full={i:tuple(j for j in range(6) if j!=i) for i in phases}
    matched=[];prefix=[];high=[]
    for i in (2,3,4):
        odd={2:F(1,2),3:F(1,2),4:F(3,4)}[i]
        for rho in phases[i]:
            value=(truncated[i],rho,1,0)
            derivative=(truncated[i],(rho+1)%6,0,1)
            matched.append((value,derivative,odd,i==3))
            prefix.append(((full[i],rho,1,0),odd))
    for i,phs in phases.items():
        for rho in phs:
            high.append(((truncated[i],rho,0,0), F(1,2) if i in (1,2) else F(3,4)))
    return matched,prefix,high


def verify_geometry(lag):
    for x in V_LO:
        u=F('.375')-x
        b=1-5*x
        assert lag<u<x and 0<b<u
        assert 2*x>F('.375') and 4*x>F('.75')
        assert max(lag,b)<F('.75')-3*x<u
        assert lag+3*x<F('.75') and b+3*x<F('.75')
        assert 3*x<F('.75')
    matched,_,_=modes()
    for value,_,_,_ in matched:
        I,rho,_,_=value
        omitted=next(i for i in range(5) if i not in I)
        assert pshape(((0,)+I,rho,1,0))==tuple(
            a+omitted*b for a,b in zip(pshape(((0,1,2,3,4),rho,1,0)),pshape(value)))


def row_add(A,B,m,p=MOD):
    return tuple((a-m*b)%p for a,b in zip(A,B))


def add_direction(basis, v):
    data=list(v)
    for j,row in basis:
        x=data[j]
        if x:
            for k in range(j,8):
                data[k]=(data[k]-x*row[k])%MOD
    i=next((i for i,x in enumerate(data) if x),None)
    if i is None:
        return None
    inv=pow(data[i],-1,MOD)
    col=tuple(x*inv%MOD for x in data)
    answer=[(j,row_add(row,col,row[i]) if row[i] else row) for j,row in basis]
    return tuple(sorted(answer+[(i,col)]))


def inside(basis,v):
    if not basis:
        return not any(v)
    data=list(v)
    for j,row in basis:
        x=data[j]
        if x:
            for k in range(j,8):
                data[k]=(data[k]-x*row[k])%MOD
    return not any(data)


def quotient(all_modes):
    dense=()
    for rho in (0,1):
        dense=FOUR['insert'](dense,pshape(((0,1,2,3,4),rho,1,0)))
    free=[j for j in range(10) if j not in {i for i,_ in dense}]
    directions={}
    maximum=0
    for mode in all_modes:
        qv=FOUR['reduce_row'](pshape(mode),dense)
        factor=lcm(*(qv[i].denominator for i in free))
        vv=[int(factor*qv[i]) for i in free]
        assert any(vv)
        maximum=max(maximum,*map(abs,vv))
        first=next(a for a in vv if a)
        directions[mode]=tuple(x*pow(first%MOD,-1,MOD)%MOD for x in vv)
    assert (3*maximum)**8<MOD
    return directions,maximum


def bit_patterns(all_modes):
    directions,maximum=quotient(all_modes)
    vectors=tuple(dict.fromkeys(directions.values()))
    mode_index={mode:vectors.index(v) for mode,v in directions.items()}
    assert (len(all_modes),len(vectors),maximum)==(26,20,57)
    print('shapes',len(all_modes),'directions',len(vectors),'Hadamard coordinate',maximum,flush=True)
    leaves={()}
    known={()}
    for i in range(7):
        nxt=set()
        for basis in leaves:
            for v in vectors:
                found=add_direction(basis,v)
                if found is not None:
                    nxt.add(found)
        print('rank',i+1,'flats',len(nxt),flush=True)
        known.update(nxt)
        leaves=nxt
    bits={tuple(inside(basis,v) for v in vectors) for basis in known}
    assert len(bits)==len(known)
    assert len(bits)==10336
    return mode_index,bits


def integer_patterns(parsed):
    matched,prefix,high,mindex,bits=parsed
    # Four times each coefficient of ell,h,f,g, respectively.
    lengths=[(int(4*density),int(even),0,0) for _,_,density,even in matched]
    def add(a,b):
        return tuple(x+y for x,y in zip(a,b))
    def twice(a):
        return tuple(2*x for x in a)
    ans=set()
    for bits_old in product((False,True),repeat=6):
        extra=tuple(sum(v[i] for v,s in zip(lengths,bits_old) if s) for i in range(4))
        ans.add((extra,extra))
    for zero in bits:
        r=c=(0,0,0,0)
        optional=[]
        for (v,a,density,_),size in zip(matched,lengths):
            value_zero,derivative_zero=zero[mindex[v]],zero[mindex[a]]
            if not derivative_zero:
                below=(0,0,0,int(4*density))
                r,c=add(r,below),add(c,below)
            if not value_zero:
                r,c=add(r,size),add(c,twice(size))
            elif not derivative_zero:
                r,c=add(r,twice(size)),add(c,twice(size))
            else:
                optional.append(size)
        for v,density in prefix:
            if not zero[mindex[v]]:
                extra=(0,0,int(density*4),0)
                r,c=add(r,extra),add(c,extra)
        for v,density in high:
            if not zero[mindex[v]]:
                extra=(0,int(density*4),0,0)
                r,c=add(r,extra),add(c,extra)
        extras={(0,0,0,0)}
        for size in optional:
            extras.update({add(v,size) for v in extras})
        ans.update((add(r,v),add(c,v)) for v in extras)
    return ans


def patterns(lag,left,right,integers):
    mid=(left+right)/2
    corner=(1-lag)/5
    known=((F(4),-F('.625')) if mid<corner else (-F(1),F('.375')-lag),
           (F(2),-F('.375')),
           (-F(5),1-lag) if mid<corner else (F(0),F(0)),
           (F(5),lag-1) if mid>corner else (F(0),F(0)))
    def line(w):
        return tuple(sum(v[i]*a for v,a in zip(known,w))/4 for i in range(2))
    weights=set(w for pair in integers for w in pair)
    lines={w:line(w) for w in weights}
    return {(lines[r],lines[c]) for r,c in integers}


def replace_upper(events,lag,band,parsed):
    lo,hi=band
    corner=(1-lag)/5
    cuts=sorted({lo,hi}|({corner} if lo<corner<hi else set()))
    details=[]
    weights=(2,3,4,5,6,7,8,9,10,11,12,14)
    for left,right in zip(cuts,cuts[1:]):
        m,b=(F(4),-F('.625')) if (left+right)/2<corner else (-F(1),F('.375')-lag)
        removed=defaultdict(lambda:ZERO)
        PAIR['include'](removed,left,right,[((n*m+2*j)/4,(n*b-F('.375')*j)/4)
                                           for n in weights for j in (0,1,2)])
        for cut,abc in removed.items():
            events[cut]=PAIR['add'](events[cut],tuple(-v for v in abc))
        p=patterns(lag,left,right,parsed)
        details.append((len(p),FOUR['add_profile'](events,left,right,p)))
    return details


if __name__=='__main__':
    matched,prefix,high=modes()
    mode_index,bits=bit_patterns(tuple(dict.fromkeys([
        mode for v,d,*_ in matched for mode in (v,d)
    ]+[mode for mode,*_ in prefix+high])))
    print('zero sets',len(bits),flush=True)
    integers=integer_patterns((matched,prefix,high,mode_index,bits))
    print('integer rank/charge pairs',len(integers),flush=True)
    four=FOUR['zerosets']()
    for lag,auto in (
        (F('.039'),(F('.334'),F('.3358'))),
        (F('.0414'),(F('.3334'),F('.33355'))),
    ):
        verify_geometry(lag)
        events,_=FOUR['top_with_exact_four'](lag,auto,(F('.225'),F('.249')),four)
        info=replace_upper(events,lag,V_LO,integers)
        estimate,where=WIDE['sample_max'](events)
        bound=F('.14397') if lag==F('.039') else F('.14328')
        cells=WIDE['check_exact_bound'](events,bound)
        print(lag,'upper 5 full','cap',bound,estimate,where,'info',info,'cells',cells,flush=True)
