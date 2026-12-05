"""Exact rational geometry and full-head checks in blocks eighteen through twenty-four."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, lcm
from pathlib import Path
from runpy import run_path


OUT=Path(__file__).resolve().parent
P=run_path(str(OUT/'zeta7-euler-thirteen-fourteen-check.py'))
SIGMA,LAG,RHO=F(3,8),F('.0414'),F('.3336')
PREV=P['prev']
PARENT=P['parent']
TRIPLE,FIELD,W,ADD,MUL,SCALE,ABEL,COEFFS=(
    PREV[n] for n in ('TRIPLE','FIELD','W','ADD','MUL','SCALE','ABEL','COEFFS'))


def blocks(nu):
    lo,hi=F(1,nu+1),F(1,nu)
    e_min,e_max=int(RHO/hi),int(RHO/lo)
    for e in range(e_min,e_max+1):
        a,b=max(lo,RHO/(e+1)),min(hi,RHO/e)
        if a<b:
            yield a,b,e


def cells(nu,e,lo,hi):
    edges=[(a,-i) for a in (SIGMA,F('.75'),F(1)) for i in range(nu+1)]
    edges += [(F(0),0),(F(0),1),(SIGMA,-e),(SIGMA,-e-1),(LAG,0)]
    cuts=sorted({lo,hi}|{F(a-b,j-i) for (a,i),(b,j) in combinations(edges,2)
                      if i!=j and lo<F(a-b,j-i)<hi})
    for a,b in zip(cuts,cuts[1:]):
        x=(a+b)/2
        coords=sorted({F(0),x}|{v+i*x for v,i in edges if 0<v+i*x<x})
        yield a,b,x,coords


def scan(nu,e,lo,hi,primes=(3,5,7)):
    mod=lcm(4,*primes)
    phase_masks=[{i for i in range(nu+1)
                  if (rho+i)%4==0 or any((rho+i)%p==0 for p in primes)}
                 for rho in range(mod)]
    chunks=[]
    for left,right,x,coords in cells(nu,e,lo,hi):
        u=SIGMA-e*x
        h=k=0
        modes_by_cap=defaultdict(set)
        node_patterns=defaultdict(set)
        interior={(t+r)/2 for t,r in zip(coords,coords[1:])}
        for y in sorted(interior|set(coords[1:-1])):
            physical={i for i in range(nu+1) if y+i*x<=1}
            base={i for i in physical if y+i*x<=SIGMA}
            low_even={i for i in physical if y+i*x<=F('.75')}
            for phase, phase_roots in enumerate(phase_masks):
                required=(phase_roots|base|{i for i in low_even if (phase+i)%2==0})&physical
                h0=nu-len(required)
                cap=h0-int(y>u)
                k=max(k,cap)
                h=max(h,h0)
                if cap<3:
                    continue
                shape=tuple(sorted(required))
                if y<=u:
                    for shift in range(1+int(y+x<=u)):
                        modes_by_cap[cap].add((shape,(phase+shift)%6,e,shift))
                        if y in interior and LAG<y+shift*x<u:
                            node_patterns[cap].add((shape,(phase+shift)%6,e,shift))
                else:
                    modes_by_cap[cap].add((shape,phase%6,e-1,0))
                    if y in interior:
                        node_patterns[cap].add((shape,phase%6,e-1,0))
        tops,node=modes_by_cap[k],node_patterns[k]
        if chunks and chunks[-1][1]==left and chunks[-1][2:]==(h,k,tops,node):
            chunks[-1]=(chunks[-1][0],right,h,k,tops,node)
        else:
            chunks.append((left,right,h,k,tops,node))
    return chunks


def rank(modes):
    def column(mode):
        return tuple(P['projection'](P['prev']['integer_shape'](mode)))
    vectors=sorted(set(column(mode) for mode in modes))
    basis=[]
    for v in vectors:
        vector=list(map(F,v))
        for i,row in basis:
            coeff=vector[i]
            vector=[a-coeff*b for a,b in zip(vector,row)]
        piv=next((i for i,a in enumerate(vector) if a),None)
        if piv is not None:
            basis.append((piv,[a/vector[piv] for a in vector]))
    return len(basis)


def certify_geometry():
    observed={}
    for nu in range(18,24):
        entries=[]
        for lo,hi,e in blocks(nu):
            for a,b,h,k,top,active in scan(nu,e,lo,hi):
                rr=rank(top)
                assert rr==rank(active) and h<=k+1 and h<e+1
                entries.append((e,a,b,h,k,len(top),rr))
        observed[nu]=entries
        print(nu,[(e,str(a),str(b),h,k,m,rr) for e,a,b,h,k,m,rr in entries],flush=True)
    assert [(len(observed[n]),tuple(v[6] for v in observed[n])) for n in range(18,24)]==[
        (2,(3,4)),(2,(4,4)),(2,(2,4)),(2,(2,3)),(3,(4,4,4)),(2,(4,4))]
    assert [(tuple(v[3] for v in observed[n]),tuple(v[4] for v in observed[n])) for n in range(18,24)]==[
        ((5,5),(5,5)),((5,5),(5,5)),((6,6),(6,5)),((6,6),(6,6)),
        ((6,6,6),(6,6,6)),((6,6),(6,6))]
    first,second=F('.0413'),F(1,25)
    chunks=scan(24,8,second,first)
    assert len(chunks)==1
    lo,hi,h,k,top,active=chunks[0]
    assert (lo,hi,h,k)==(second,first,6,6)
    assert len(top)==14 and not active
    assert all(len(I)==18 and e==8 and shift==0 for I,rho,e,shift in top)
    assert RHO/9<second<first<RHO/8 and first<LAG
    rho_plus=RHO+first
    terms=[F(1)]
    for j in range(1,9):
        terms.append(terms[-1]*F('2.21')/j)
    assert sum(terms)>rho_plus/first and first*(1+F('2.21'))<F('.133')
    print('protected inverse prefix:',lo,hi,len(top),'ordinary top modes',flush=True)


def local_shapes(d,p,q,e,kappa,R,L,H):
    r=R-L-H+1
    u=R-e*q
    nu=d//q
    deleted=PREV['FOUR']['separated_roots'](d,p)
    kept=tuple(sorted(set(range(1,d+1))-deleted))
    unit=pow(TRIPLE['unit_denominator'](kept,q),-1,q)
    by_class=[[] for _ in range(q)]
    for a in kept:
        by_class[a%q].append(a)
    assert q*q>d and e*q<=r<(e+1)*q and u-L<q
    modes=[]
    for t in range(1,q):
        I=tuple((a-t)//q for a in by_class[t])
        depth=nu-len(I)-int(t>u)
        assert depth<=kappa
        if depth<kappa:
            continue
        sigma=(-1)**len(I)*unit*TRIPLE['product_mod']((a-t for a in kept if a%q!=t),q)%q
        rho=t*pow(q,-1,6)%6
        if t<=u:
            modes.extend((v,None,sigma,(I,(rho+(v-t)//q)%6,e,(v-t)//q)) for v in range(t,u+1,q))
        else:
            modes.append((None,t,sigma,(I,rho,e-1,0)))

    def predicted(poly):
        seq=COEFFS(r-e*q,poly)
        result=[FIELD.zero]*(nu-kappa+1)
        for v,t,sigma,mode in modes:
            values=PREV['integer_shape'](mode)
            if q%6==5:
                values=[(a+b,-b) for a,b in values]
            if v is not None:
                amplitude=seq[v]
            else:
                amplitude=-e*sum(a*pow(t-j,-1,q) for j,a in enumerate(seq))
            for i,coeff in enumerate(values):
                result[i]=ADD(result[i],SCALE(coeff,amplitude*sigma,q),q)
        assert result[0]==FIELD.zero
        return result

    return kept,r,predicted,modes


def exact_repair(d,p,q,e,kappa):
    R,L,H=3*d//8-1,414*d//10000,6
    kept,r,predict,_=local_shapes(d,p,q,e,kappa,R,L,H)
    seed=[1]+[0]*(L+H-1)
    axes=[[0]*j+[p*p]+[0]*(L+H-1-j) for j in range(L,L+H)]

    def compact(poly):
        result=predict(poly)
        assert result==PARENT['direct_compact'](kept,COEFFS(r,poly),q,d//q,kappa)
        return result

    def projection(poly):
        return poly[1]+ABEL(poly[1:],q,1,q)

    def leading(poly):
        out=ABEL(poly[1:],q,1,q)
        for _ in range(6):
            out=MUL(out,poly[1],q)
        return -FIELD.trace(out)%q

    if not leading(predict(seed)):
        seed=next([a+k*b for a,b in zip(seed,axis)] for axis in axes for k in range(1,8)
                  if leading(predict([a+k*b for a,b in zip(seed,axis)])))
    before=compact(seed)
    rows=[list(xs)+[-target] for xs,target in zip(zip(*(projection(predict(a)) for a in axes)),
                                                  projection(before))]
    weights=TRIPLE['solve'](rows,q,H)
    repair=[a+sum(k*col[j] for k,col in zip(weights,axes)) for j,a in enumerate(seed)]
    assert projection(compact(repair))==(0,0,0,0)
    val=PREV['full_head_valuator'](kept,q,d//q,r,R)
    depths=[val(a) for a in (seed,repair)]
    assert depths[0]==7*(kappa+1) and (depths[1]=='<=13' or depths[1]<=7*kappa),depths
    print('actual block head',d,q,'e',e,'depths',depths,flush=True)


def exact_prefix():
    d,p,q,e=3825,1913,157,8
    R,L,H=3*d//8-1,414*d//10000,6
    kept,r,predict,modes=local_shapes(d,p,q,e,6,R,L,H)
    assert len(modes)==1 and modes[0][0]==62
    prefix=413*d//10000
    direct=[1]+[0]*(L+H-1)
    direct[62]=1
    fixed=[comb(r+j-1,j) for j in range(prefix)]+[0]*(L+H-prefix)
    before,after=[PARENT['direct_compact'](kept,COEFFS(r,a),q,d//q,6) for a in (direct,fixed)]
    assert before==predict(direct) and after==predict(fixed)
    assert any(a!=FIELD.zero for a in before) and all(a==FIELD.zero for a in after)
    val=PREV['full_head_valuator'](kept,q,d//q,r,R)
    depths=[val(a) for a in (direct,fixed)]
    assert depths[0]==49 and (depths[1]=='<=13' or depths[1]<=42),depths
    print('actual long inverse prefix',d,q,'prefix',prefix,'depths',depths,flush=True)


if __name__=='__main__':
    certify_geometry()
    exact_repair(897,449,47,6,5)
    exact_repair(957,479,41,7,6)
    exact_prefix()
