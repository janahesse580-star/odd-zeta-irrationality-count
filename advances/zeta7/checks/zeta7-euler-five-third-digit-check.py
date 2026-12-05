"""Exact local ranks and true rational heads in the two five-block windows."""

from itertools import combinations
from math import comb, factorial
from pathlib import Path
from runpy import run_path


HERE=Path(__file__).parent
OLD=run_path(str(HERE/'zeta7-euler-five-six-full-second-digit-check.py'))
THREE=run_path(str(HERE/'zeta7-euler-three-full-second-digit-check.py'))
DET, SHAPE, TRIPLE, FIELD, W, COEFFS, ADD, SCALE=(
    OLD[n] for n in ('DET','SHAPE','TRIPLE','FIELD','W','COEFFS','ADD','SCALE'))
NUMERATOR=OLD['OLDER']['SECOND']['numerator']
SOLVE=THREE['solve_prime_power']
ABEL, MUL, MULPOLY=OLD['ABEL'],OLD['MUL'],OLD['OLDER']['SECOND']['mulpoly']


def check_modes():
    ordinary=OLD['basis_singles'](5)
    dense=[((0,1,2,3,4),rho,1,0) for rho in (0,1)]
    derivative=[((0,1,2,3),rho,0,1) for rho in (1,5)]
    rows=[sum((SHAPE(m)+[FIELD.zero]*6)[1:6],()) for m in ordinary+dense+derivative]
    assert DET(rows)==2304
    print('single, dense, derivative ten-coordinate determinant',DET(rows),flush=True)


def check_dense(q,r,L,H,jet7=False):
    d=397
    R=r+L+H-1
    u,b=R-q,d-5*q
    deleted={151,157,302,314,359}
    kept=sorted(set(range(1,d+1))-deleted)
    P=TRIPLE['product_mod']
    modulus=q**6
    den=TRIPLE['unit_denominator'](kept,q)
    inv_unit=pow(den,-1,modulus)
    scale=(-1)**(b+len(deleted)+r-q)*factorial(r-q)*inv_unit%q
    roots=[]
    for k in range(R+1):
        roots.append((NUMERATOR(kept,k,q,modulus,6),NUMERATOR(kept,k,1,q,8)[6:]))

    E=SHAPE(((0,1,2,3,4),0,1,0))
    if q%6==5:
        E=[(a+c,-c) for a,c in E]
    w=W[q%6]
    difference=ADD(FIELD.one,SCALE(w,-1,q),q)
    images=[]
    for degree in range(8):
        coefficients=[]
        for t in range(L,L+H):
            def at(j):
                return P((t-i for i in range(L,R+1) if not j<=i<=j+r),modulus)
            wanted=t*P((t-a for a in deleted),modulus)**5*pow(t,degree,modulus)
            wanted-=sum(a*at(j) for j,a in zip(range(L,t),coefficients))
            coefficients.append(wanted*pow(at(t),-1,modulus)%modulus)
        C=COEFFS(r,[0]*L+coefficients)
        compact=[FIELD.zero]*6
        physical=[FIELD.zero]*2
        for k,c in enumerate(C):
            compact=[ADD(a,SCALE(W[k%6],c*z*inv_unit,modulus),modulus)
                     for a,z in zip(compact,roots[k][0])]
            physical=[ADD(a,SCALE(W[k%6],c*b*inv_unit,q),q)
                      for a,b in zip(physical,roots[k][1])]
        assert all(c%q**5==0 for pair in compact for c in pair)
        actual=[tuple(c//q**5 for c in a) for a in compact]
        possible=[FIELD.zero]*6
        possible6=FIELD.zero
        possible7=FIELD.zero
        for v in range(L,u+1):
            t=v%q
            if not t or any((a-t)%q==0 for a in deleted):
                continue
            wt=P((t-j for j in range(1,b+1) if j!=t),q)*pow(
                P((v-j for j in range(L,u+1) if j!=v),q),-1,q)%q
            dt=P((t-a for a in deleted),q)
            main=SCALE(W[v%6],scale*v*wt*pow(dt,4,q)*pow(v,degree,q),q)
            if t>b:
                possible=[ADD(a,MUL(main,x,q),q) for a,x in zip(possible,E)]
                eta=sum(pow(t-j,-1,q) for j in range(1,b+1))-sum(pow(t-a,-1,q) for a in deleted)
                squares=sum(pow(t-j,-2,q) for j in range(1,b+1))-sum(pow(t-a,-2,q) for a in deleted)
                sept=(eta*eta-squares)*pow(2,-1,q)%q
            else:
                eta=1
                sept=sum(pow(t-j,-1,q) for j in range(1,b+1) if j!=t)-sum(
                    pow(t-a,-1,q) for a in deleted)
            possible6=ADD(possible6,SCALE(MUL(main,difference,q),eta,q),q)
            possible7=ADD(possible7,SCALE(MUL(main,difference,q),sept,q),q)
        assert actual==possible,(degree,actual,possible)
        assert physical[0]==possible6,(degree,physical[0],possible6)
        if jet7:
            assert physical[1]==possible7,(degree,physical[1],possible7)
        images.append(actual[5]+physical[0]+(physical[1] if jet7 else ()))
    size=6 if jet7 else 4
    minor=next((DET(rows)%q for rows in combinations(images,size) if DET(rows)%q),None)
    assert minor
    print('guarded dense rank',size,'q',q,'fold',u-q,'minor mod q',minor,flush=True)


def second_unit_moment(kept,C,q,h):
    modulus=q*q
    unit=pow(TRIPLE['unit_denominator'](kept,q),-1,modulus)
    normalized=[]
    for k in range(q+len(C)-1):
        numerators=NUMERATOR(kept,k,q,q**4,4)
        assert all(x%modulus==0 for x in numerators)
        normalized.append([x//modulus*unit%modulus for x in numerators])
    total=FIELD.zero
    for b in range(1,q):
        Q=[FIELD.zero]*4
        for j,c in enumerate(C):
            Q=[ADD(a,SCALE(W[j%6],c*f,modulus),modulus) for a,f in zip(Q,normalized[b+j])]
        rational=[(comb(h+i-1,i)*(-q)**i*pow(b,-h-i,modulus),0) for i in range(2)]
        value=ABEL(MULPOLY(Q,rational,modulus),q,0,modulus)
        total=ADD(total,MUL(W[b%6],value,modulus),modulus)
    assert all(a%q==0 for a in total)
    return tuple(a//q for a in total)


def check_full_head(args):
    d,p,q,r,L,H=args
    R=r+L+H-1
    kept,deleted,_,seed,_,unit_scalar,deepest=OLD['locally'](*args)
    modulus=q**5
    inv_unit=pow(TRIPLE['unit_denominator'](kept,q),-1,modulus)
    numerators=[NUMERATOR(kept,k,1,modulus,7) for k in range(R+1)]

    def physical(P):
        C=COEFFS(r,P)
        out=[FIELD.zero]*7
        for k,a in enumerate(C):
            out=[ADD(c,SCALE(W[k%6],a*b*inv_unit,modulus),modulus)
                 for c,b in zip(out,numerators[k])]
        return out

    base=physical(seed)
    axes=[[0]*j+[p*p]+[0]*(L+H-1-j) for j in range(L,L+H)]
    images=[physical(a) for a in axes]
    rows=[]
    for degree,exp in enumerate((5,4,3,2,1,1),1):
        factor=q**(5-exp)
        for k in range(2):
            rows.append([(v[degree][k]%q**exp)*factor for v in images]+
                        [(-base[degree][k]%q**exp)*factor])
    if deepest:
        rows.append([q**4*unit_scalar(a) for a in axes]+[0])
        def unit_second_scalar(P):
            c=COEFFS(r-q,P)
            return sum(sigma*sum(a*pow(t-k,-3,q) for k,a in enumerate(c)) for t,sigma in deepest)%q
        w=W[q%6]
        moment_weight=MUL(W[-2*q%6],ADD((3,0),SCALE(w,-2,q),q),q)
        assert second_unit_moment(kept,COEFFS(r,seed),q,2)==SCALE(moment_weight,unit_second_scalar(seed),q)
        rows.append([q**4*unit_second_scalar(a) for a in axes]+[q**4*(-unit_second_scalar(seed)%q)])
    coefficients=SOLVE(rows,H,q,modulus)
    out=THREE['combine'](seed,axes,coefficients)
    actual=physical(out)
    assert all(c%q**e==0 for pair,e in zip(actual[1:],(5,4,3,2,1,1)) for c in pair)
    assert not deepest or unit_scalar(out)==0
    if deepest:
        assert not unit_second_scalar(out) and second_unit_moment(kept,COEFFS(r,out),q,2)==FIELD.zero
    depths=OLD['exact_head_depths'](kept,q,5,[COEFFS(r,a) for a in (seed,out)],cutoff=5)
    assert depths[0]==7 and depths[1] in (5,'<=4'),depths
    print('actual five-block head',args,'u-q',R-2*q,'depths',depths,flush=True)


if __name__=='__main__':
    check_modes()
    check_dense(71,75,14,60)
    check_dense(79,91,12,45)
    check_full_head((397,199,71,105,14,30))
    check_full_head((397,199,79,99,12,37))
