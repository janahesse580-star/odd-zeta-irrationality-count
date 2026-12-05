"""Exact rank, Hermite directions, unit gate and full heads in all four windows."""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from runpy import run_path


PARENT=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-seven-nine-next-check.py')))
OLDER=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-seven-nine-check.py')))
FOUR,TRIPLE,FIELD,W,COEFFS,ADD,SCALE,MUL,ABEL=(PARENT[n] for n in
    ('FOUR','TRIPLE','FIELD','W','COEFFS','ADD','SCALE','MUL','ABEL'))
DET=PARENT['determinant']
SHAPE=PARENT['integer_shape']


def basis_singles(n):
    pairs={5:((2,3),(2,5),(3,2),(3,4),(4,0),(4,4)),
           6:((3,2),(3,4),(4,1),(4,3),(5,0),(5,2))}
    return [(tuple(i for i in range(n) if i!=j),rho,n-4,0) for j,rho in pairs[n]]


SIX_PAIRS=[((0,1,2,3,4),2,2,0),((0,1,2,3,5),1,2,0),((0,1,2,3,6),3,2,0),
           ((0,1,2,4,5),2,2,0),((0,1,2,4,5),4,2,0)]
FIVE=basis_singles(5)+[((0,1,2),5,0,1),((0,1,3),4,0,1)]
UPPER6=basis_singles(6)+[((0,1,2,4),3,1,1),((0,1,2,3),4,1,1),((0,1,3),4,0,1)]
LOWER6=SIX_PAIRS+[((0,1,2,4),3,1,1),((0,1,3,4),5,1,0),((0,1,3),3,1,0),((0,1,3),4,0,1)]


def vector(mode,n):
    P=SHAPE(mode)+[FIELD.zero]*n
    return sum(P[1:n],())


def six_geometry(lo,hi):
    breaks=[(a,-i) for a in (F(3,8),F(3,4),F(1)) for i in range(7)]+[(0,0),(0,1)]
    xs=sorted({lo,hi}|{F(a-b,j-i) for a,i in breaks for b,j in breaks if i!=j
                       and lo<F(a-b,j-i)<hi})
    xs=xs+[(a+b)/2 for a,b in zip(xs,xs[1:])]
    low,high,old=set(),set(),set()
    cells=0
    for x in xs:
        cuts=sorted({F(0),x}|{a+i*x for a,i in breaks if 0<a+i*x<x})
        for y in cuts[1:-1]+[(a+b)/2 for a,b in zip(cuts,cuts[1:])]:
            cells+=1
            sites=tuple(i for i in range(7) if y+i*x<=1)
            for rho in range(12):
                can_delete=[i for i in sites if y+i*x>F(3,8) and (rho+i)%3
                            and (rho+i)%4 and ((rho+i)%2 or y+i*x>F(3,4))]
                for size in (4,5):
                    for gone in combinations(can_delete,len(sites)-size):
                        I=tuple(i for i in sites if i not in gone)
                        if size==4:
                            high.add((I,rho%6,1,0))
                            if y<=F(3,8)-2*x:
                                old.add((I,rho%6,2,0))
                        elif y<=F(3,8)-2*x:
                            low.add((I,rho%6,2,0))
    all_modes=low|high|old
    for I,rho,_,_ in old:
        all_modes.add((I,(rho+1)%6,1,1))
        all_modes.add(((0,)+I,rho,2,0))
    all_modes.update([((0,1,3),3,1,0),((0,1,3),4,0,1),((0,0,1,3),3,1,0)])
    return cells,all_modes


def check_ranks():
    assert DET([vector(k,5) for k in FIVE])==144
    assert DET([vector(k,6)[:4] for k in SIX_PAIRS[:4]])==49056
    intervals=[(F(".145"),F(".156"),LOWER6,33,-2912),
               (F(".157"),F(".166"),UPPER6,21,-104832)]
    for a,b,basis,expected_cells,minor in intervals:
        cells,modes=six_geometry(a,b)
        columns=[vector(k,6) for k in basis]
        assert cells==expected_cells and DET([v[:9] for v in columns])==minor
        assert all(DET(columns+[vector(k,6)])==0 for k in modes)
        print('six root geometry',a,b,'cells',cells,'basis minor',minor,flush=True)


def locally(d,p,q,r,L,H):
    R=r+L+H-1
    nu=d//q
    e=nu-4
    u=R-e*q
    assert q*q>d and u-L<q and r>=e*q
    deleted=FOUR['separated_roots'](d,p)
    kept=sorted(set(range(1,d+1))-deleted)
    unit=pow(TRIPLE['unit_denominator'](kept,q),-1,q)
    local=[[] for _ in range(q)]
    for a in kept:
        local[a%q].append(a)
    rows=[]
    top=[]
    lifts=[]
    deepest=[]
    for t in range(1,q):
        I=tuple((a-t)//q for a in local[t])
        if len(I)>=nu:
            continue
        sigma=(-1)**len(I)*unit*TRIPLE['product_mod']((a-t for a in kept if a%q!=t),q)%q
        rho=t*pow(q,-1,6)%6
        residue=[v for v in range(t,u+1,q) if v>=L]
        if len(I)==nu-3:
            assert t>u
            rows.extend([('E',t),('D',t)])
            top.append(((I,rho,e-1,0),{('E',t):-pow(e*sigma,-1,q)}))
            deepest.append((t,sigma))
            if nu==6:
                lifts.append(((I,(rho+1)%6,0,1),{('D',t):pow(2*sigma,-1,q)}))
        elif len(I)==nu-2:
            rows.append(('E',t))
            if t<=u:
                assert t+q>u
                if residue:
                    rows.append(('R',t))
                    top.append(((I,rho,e,0),{('R',t):pow(sigma,-1,q)}))
                lifts.append(((I,(rho+1)%6,e-1,1),{('E',t):-pow(e*sigma,-1,q)}))
            else:
                lifts.append(((I,rho,e-1,0),{('E',t):-pow(e*sigma,-1,q)}))
        elif len(I)==nu-1:
            for v in residue:
                shift=(v-t)//q
                rows.append(('R',v))
                lifts.append(((I,(rho+shift)%6,e,shift),{('R',v):pow(sigma,-1,q)}))
    assert len(rows)<=H and len(set(rows))==len(rows)

    def observations(P):
        a=COEFFS(r-e*q,P)
        values=[]
        for kind,t in rows:
            if kind=='R':
                values.append(a[t]%q)
            else:
                denom_power=-1 if kind=='E' else -2
                sign=1 if kind=='E' else -1
                values.append(sign*sum(c*pow(t-j,denom_power,q)
                                       for j,c in enumerate(a) if c and t!=j)%q)
        return dict(zip(rows,values))

    columns=[observations([0]*j+[p*p]+[0]*(L+H-1-j)) for j in range(L,L+H)]

    def direction(rhs):
        systems=[[col[k] for col in columns]+[rhs.get(k,0)] for k in rows]
        return [0]*L+[p*p*a for a in TRIPLE['solve'](systems,q,H)]

    cache={}

    def compact(P,level):
        exponent=nu-level
        modulus=q**(exponent+1)
        shifts=COEFFS(r,P)
        if level not in cache:
            cache[level]=[(k,OLDER['SECOND']['numerator'](kept,k,q,modulus,exponent+1))
                          for k in range(R+1) if len(local[k%q])<=exponent]
        result=[FIELD.zero]*(exponent+1)
        for k,pol in cache[level]:
            result=[ADD(x,SCALE(W[k%6],shifts[k]*y,modulus),modulus) for x,y in zip(result,pol)]
        scale=q**exponent
        assert all(a%scale==0 for x in result for a in x)
        return [tuple(a//scale*unit%q for a in x) for x in result]

    def standard(m,level):
        poly=SHAPE(m)
        if q%6==5:
            poly=[(a+b,-b) for a,b in poly]
        return [tuple(x%q for x in a) for a in (poly+[FIELD.zero]*nu)[:nu-level+1]]

    def combine(base,axes,multiples):
        return [x+sum(c*row[j] for c,row in zip(multiples,axes)) for j,x in enumerate(base)]

    def solve_images(axes,target,level):
        columns=[sum(compact(P,level),()) for P in axes]
        systems=[list(line)+[b] for line,b in zip(zip(*columns),sum(target,()))]
        return TRIPLE['solve'](systems,q,len(axes))

    seed=[1]+[0]*(L+H-1)
    raw_axes=[direction(data) for _,data in top]
    assert all(compact(P,2)==standard(mode,2) for P,(mode,_) in zip(raw_axes,top))
    minus_top=[SCALE(a,-1,q) for a in compact(seed,2)]
    seed=combine(seed,raw_axes,solve_images(raw_axes,minus_top,2))
    assert not any(a!=FIELD.zero for a in compact(seed,2))
    before_gate=list(seed)

    def unit_scalar(P):
        obs=observations(P)
        return sum(sigma*obs[('D',t)] for t,sigma in deepest)%q

    if nu==5 and deepest:
        t,sigma=deepest[0]
        U=direction({('D',t):-unit_scalar(seed)*pow(sigma,-1,q)})
        seed=[a+b for a,b in zip(seed,U)]
        assert not unit_scalar(seed)
    lifted=[[q*x for x in v] for v in raw_axes]
    axes=list(lifted)
    for mode,data in lifts:
        P=direction(data)
        want=standard(mode,1)
        delta=[ADD(a,SCALE(b,-1,q),q) for a,b in zip(want,compact(P,1))]
        axis=combine(P,lifted,solve_images(lifted,delta,1))
        assert compact(axis,1)==want
        if nu==5:
            assert not unit_scalar(axis)
        axes.append(axis)
    before=list(seed)
    leading=OLDER['PREV']['leading_head']
    for axis in axes:
        if any(compact(axis,1)[1]) and not leading(compact(before,1),q):
            for _ in range(8):
                before=[a+b for a,b in zip(before,axis)]
                if leading(compact(before,1),q):
                    break
        if leading(compact(before,1),q):
            break
    after=combine(before,axes,solve_images(axes,[SCALE(a,-1,q) for a in compact(before,1)],1))
    assert not any(a!=FIELD.zero for a in compact(after,1))
    if nu==5 and deepest:
        assert not unit_scalar(after)
    return kept,deleted,before,after,before_gate,unit_scalar,deepest


def five_unit_moment(kept,q,shifts):
    """Compute q² times the untraced unit Abel sum using the original product."""
    modulus=q*q
    unit=pow(TRIPLE['product_mod']((j//q if j%q==0 else j for j in kept),modulus),-1,modulus)
    step=OLDER['SECOND']['numerator']
    B=[]
    for a in range(q+len(shifts)-1):
        values=step(kept,a,q,modulus*modulus,4)
        assert all(v%modulus==0 for v in values)
        B.append([v//modulus*unit%modulus for v in values])
    total=FIELD.zero
    for b in range(1,q):
        Q=[FIELD.zero]*4
        for k,c in enumerate(shifts):
            Q=[ADD(x,SCALE(W[k%6],c*y,modulus),modulus) for x,y in zip(Q,B[b+k])]
        inverse=pow(b,-1,modulus)
        weight=[(inverse,0),(-q*inverse*inverse,0)]
        polynomial=OLDER['SECOND']['mulpoly'](Q,weight,modulus)
        total=ADD(total,MUL(W[b%6],ABEL(polynomial,q,0,modulus),modulus),modulus)
    assert all(c%q==0 for c in total)
    return tuple(c//q for c in total)


def exact_head_depths(kept,q,nu,shifts_list,cutoff=7,return_residues=False):
    """Extract the actual full-head depths down to the cutoff by integer residues."""
    raw=q**(7*nu)
    modulus=q**(7*nu-cutoff+1)
    work=modulus*q**7
    unit=pow(TRIPLE['product_mod']((j//q if j%q==0 else j for j in kept),work),-1,work)
    N=len(kept)
    roots=set(kept)
    values=[0]+[0 if s in roots else TRIPLE['product_mod']((j-s for j in kept),work)
                for s in range(1,N+len(shifts_list[0]))]
    weights=[FIELD.zero]*N
    for j in range(N):
        phase=W[(2*j+2)%6]
        coeff=(-1)**j
        for i in range(j+1):
            weights[i]=ADD(weights[i],SCALE(phase,coeff,modulus),modulus)
            if i<j:
                coeff=-coeff*(j-i)//(i+1)
    numerators={}
    depths=[]
    for shifts in shifts_list:
        phases=[SCALE(W[k%6],c*unit,work) for k,c in enumerate(shifts)]
        compact=[FIELD.zero]*7
        for k,phase in enumerate(phases):
            if phase==FIELD.zero:
                continue
            if k not in numerators:
                numerators[k]=OLDER['SECOND']['numerator'](kept,k,1,work,7)
            compact=[ADD(a,SCALE(phase,b,work),work) for a,b in zip(compact,numerators[k])]
        assert compact[0]==(q**nu,0)
        inverse=[FIELD.one]
        for i in range(1,7):
            a=FIELD.zero
            for j in range(1,i+1):
                a=ADD(a,SCALE(MUL(compact[j],inverse[i-j],work),-q**(nu*(j-1)),work),work)
            inverse.append(a)
        scaled_jet=[SCALE(a,q**(nu*(6-i)),work) for i,a in enumerate(inverse)]
        total=FIELD.zero
        for s,weight in enumerate(weights,1):
            Q=FIELD.zero
            for k,power in enumerate(phases):
                if values[s+k] and power!=FIELD.zero:
                    Q=ADD(Q,SCALE(power,values[s+k],work),work)
            J=OLDER['SECOND']['evalpoly'](scaled_jet,s,work)
            residual=ADD(MUL(Q,J,work),(-raw,0),work)
            factor=q if s%q==0 else 1
            assert all(x%factor**7==0 for x in residual)
            multiplier=pow((s//factor)**7,-1,modulus)
            term=tuple(x//factor**7*multiplier%modulus for x in residual)
            total=ADD(total,MUL(weight,term,modulus),modulus)
        result=-FIELD.trace(total)%modulus
        if return_residues:
            residue_scale=q**(7*nu-cutoff)
            assert result%residue_scale==0
            depths.append(result//residue_scale)
        else:
            depths.append(7*nu-TRIPLE['valuation'](result,q) if result else f'<={cutoff-1}')
    return depths


if __name__=='__main__':
    check_ranks()
    for args in ((117,59,23,28,3,12),(157,79,29,39,5,14),(397,199,79,99,12,37),
                 (553,277,89,178,17,12),(817,409,127,262,26,18)):
        d,p,q,r,L,H=args
        kept,deleted,before,after,ungated,unit_scalar,deepest=locally(*args)
        if d//q==5 and deepest:
            epsilon=OLDER['SECOND']['reduce'](W[q%6],q)
            phase=W[-2*q%6]
            P02=ADD((3,0),SCALE(epsilon,-2,q),q)
            for P in (ungated,after):
                expected=SCALE(MUL(phase,P02,q),-unit_scalar(P),q)
                assert expected==five_unit_moment(kept,q,COEFFS(r,P))
            assert unit_scalar(ungated)!=0 and unit_scalar(after)==0
            print('actual unit residue',q,'ungated',unit_scalar(ungated),'gated',unit_scalar(after),flush=True)
        shifts=[COEFFS(r,P) for P in (before,after)]
        depths=exact_head_depths(kept,q,d//q,shifts)
        assert depths==[14,7]
        if d<200:
            heads=[TRIPLE['base']['exact_head'](d,r,FIELD,deleted,C) for C in shifts]
            assert depths==[-TRIPLE['valuation'](A,q) for A in heads]
        print('full head',d,q,'depths',depths,flush=True)
