"""Interior no-carry Euler guard reduction, seven exact moments and width certificates."""

from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
TRANSFER = run_path(str(ROOT/'zeta7-euler-guard-moment-transfer-check.py'))
GUARD = TRANSFER['guard']
FIELD = TRANSFER['field']
ABEL = TRANSFER['abel_value']
MODULO = TRANSFER['base']['modulo']


def conjugate(pair):
    a,b = pair
    return a+b,-b


def small_model(n,m):
    if n>=6:
        _,Q,U,den=GUARD['sparse_polynomials'](tuple(range(1,n+1)),set(),n,m)
        return Q,U,den
    den=factorial(n)
    Q=[FIELD.zero]*(n+1)
    for k in range(m+1):
        phase=TRANSFER['layer']['OMEGA'][k%6]
        weight=(-1)**k*comb(m,k)
        for j,c in enumerate(TRANSFER['base']['shifted_numerator'](n,k,set())):
            Q[j]=FIELD.add(Q[j],FIELD.scale(phase,weight*c))
    J=[FIELD.one]
    for i in range(1,7):
        value=FIELD.zero
        for j in range(1,min(i,n)+1):
            value=FIELD.add(value,FIELD.scale(FIELD.multiply(Q[j],J[i-j]),-den**(j-1)))
        J.append(value)
    U=[FIELD.zero]*n
    for i,x in enumerate(Q):
        for j,y in enumerate(J):
            if i+j>=7:
                U[i+j-7]=FIELD.add(U[i+j-7],FIELD.scale(FIELD.multiply(x,y),den**(6-j)))
    return Q,U,den


def check_moments():
    cases = (
        (199,39,17,0,{41,53,67,71,79,101,199}),
        (199,39,17,5,{41,53,67,71,79,101,199}),
        (199,39,17,1,{41,53,67,71,79,101}),
        (211,39,19,1,{41,53,61,67,71,113,211}),
        (233,57,17,3,{59,61,83,101,109,233}),
        (155,38,13,2,{41,47,53,71,83,107}),
        (163,55,7,5,{61,67,71,89,101,163}),
        (276,25,5,1,{31,43,71,83,101,137}),
    )
    residues = []
    for d,N,q,twist,D in cases:
        scale=q
        while scale*q<=d:
            scale*=q
        n,b = divmod(d,scale)
        m,c = divmod(N,scale)
        assert q>3 and N<min(D)
        assert N-twist>=len(D) and 0<=twist<=c<=b
        assert all(a%q for a in D)
        K = tuple(j for j in range(1,d+1) if j not in D)
        _,Q,U,den = GUARD['sparse_polynomials'](K,D,d,N,twist)
        small_Q,small_U,small_den = small_model(n,m)
        for j in range(len(Q)):
            reduced = tuple(F(x,small_den) for x in small_Q[j]) if j<len(small_Q) else FIELD.zero
            if scale%6==5:
                reduced = conjugate(reduced)
            assert all(MODULO(F(scale**j*x,den)-y,q)==0
                       for x,y in zip(Q[j],reduced))
        for l in range(1,8):
            large = ABEL(Q[l:],den)
            small = ABEL(small_Q[l:],small_den)
            if scale%6==5:
                small=conjugate(small)
            assert all(MODULO(scale**l*x-y,q)==0 for x,y in zip(large,small))
        A = -FIELD.trace(ABEL(U,den**7))
        reduced_A = -FIELD.trace(ABEL(small_U,small_den**7))
        assert MODULO(scale**7*A-reduced_A,q)==0
        residues.append((d,q,scale,n,m,MODULO(reduced_A,q)))
    print('Exact full seven-moment reduction and true heads:',residues,flush=True)


def windows(rho,maximum):
    inside = []
    outside = []
    for n in range(1,maximum+1):
        for m in range(1,n):
            lo=max(F(1,n+1),rho/(m+1))
            hi=min(F(1,n),rho/m,(1-rho)/(n-m),rho)
            if lo<hi:
                inside.append((n,m,lo,hi))
        if 7<=n<=30:
            lo=max(F(1,n+1),rho)
            hi=(1-rho)/n
            if lo<hi:
                outside.append((n,lo,hi))
    return inside,outside


def convolve_linear(poly,a,b,p):
    return [(a*u+b*v)%p for u,v in zip(poly+[0],[0]+poly)]


def split_heads(maximum, p):
    facts=[1]
    for j in range(1,maximum+2):
        facts.append(facts[-1]*j%p)
    invfacts=[pow(f,-1,p) for f in facts]
    roots=[w for w in range(1,p) if (w*w-w+1)%p==0]
    assert len(roots)==2
    phases=[]
    for w in roots:
        unit=w*pow(1-w,-1,p)%p
        abel=[unit]
        for j in range(1,maximum+1):
            total=sum(abel[i]*invfacts[i]*invfacts[j-i] for i in range(j))
            abel.append(unit*(1+facts[j]*total)%p)
        phases.append((w,abel))
    full=[[1]]
    for j in range(1,maximum+1):
        full.append(convolve_linear(full[-1],1,-pow(j,-1,p),p))

    def head(n,m):
        total=0
        for w,abel in phases:
            E=full[n][:]
            Q=[0]*(n+1)
            for k in range(m+1):
                weight=comb(m,k)*pow(-w,k,p)%p
                for j,x in enumerate(E):
                    Q[j]=(Q[j]+weight*x)%p
                if k==m:
                    break
                # E_n(z+k+1)=-(z+k)E_n(z+k)/(n-k-z).
                quot=[0]*n
                quot[-1]=-E[-1]%p
                for j in range(n-1,0,-1):
                    quot[j-1]=((n-k)*quot[j]-E[j])%p
                assert E[0]==(n-k)*quot[0]%p
                E=convolve_linear(quot,-k,-1,p)
            assert Q[0]==1
            J=[1]
            for j in range(1,7):
                J.append(-sum(Q[i]*J[j-i] for i in range(1,j+1))%p)
            total-=sum(J[i]*sum(Q[j]*abel[j-7+i] for j in range(7-i,n+1))
                       for i in range(7))
        return total%p
    return head


def check_windows():
    head=split_heads(500,1009)
    backup=split_heads(500,1033)
    logs=GUARD['repair']['log_bounds']
    log_two=logs(F(2))[0]

    def ln_lower(x):
        shift=0
        while x>=2:
            shift+=1
            x/=2
        return shift*log_two+logs(x)[0]

    bounds=(
        (F('.081'),80,F('.872337'),F('.872339'),F('.23320'),F('.13502'),F('5.00892')),
        (F(1,280),500,F('.992956'),F('.992957'),F('.02123'),F('.10972'),F('4.86292')),
    )
    for rho,maximum,a,b,decay,saving,difference in bounds:
        inside,outside=windows(rho,maximum)
        for n,m,*_ in inside:
            assert head(n,m) or backup(n,m),(rho,n,m)
        in_width=sum(hi-lo for n,m,lo,hi in inside)
        out_width=sum(hi-lo for n,lo,hi in outside)
        W=in_width+out_width
        def derivative(x):
            return (1-2*rho)*x*x+(-3+2*rho)*x+2*(1-rho)
        assert derivative(a)>0>derivative(b)
        real=((1-rho)*ln_lower((1-b+b*b)/(b*b))
              +rho*ln_lower((1-a+a*a)/((1-a)**2)))/2
        assert real>decay
        savings=W+rho
        assert savings>saving
        cap=F(209,42)+F(99,20)*rho-savings
        assert cap-decay<difference
        print('rho',rho,'interior blocks',len(inside),'interior width',float(in_width),
              'total width',float(W),'common saving',float(savings),
              'cap',float(cap),'sufficient gap',float(cap-decay),flush=True)
    # Independent exact comparison of the modular evaluators.
    p=1009
    for n,m in ((12,1),(23,1),(35,2),(62,5)):
        _,_,U,den=GUARD['sparse_polynomials'](tuple(range(1,n+1)),set(),n,m)
        exact=-FIELD.trace(ABEL(U,den**7))
        assert MODULO(exact,p)==head(n,m)


def check_direct_combination():
    restore=run_path(str(ROOT/'zeta7-euler-restore-auxiliary-mixing-check.py'))
    mix=restore['mix']
    d,p,N,q0,q1,q2=311,157,21,293,307,311
    deleted={q0,q1,q2}|set(range(29,d+1,29))|set(range(41,d+1,41))
    m=N-1
    z=next(z for z in range(19) if all(restore['expected'](d,q,m,z,False)
                       !=restore['expected'](d,q,m,z,True) for q in (q0,q1,q2)))
    Aref,Awit,Atarget=[restore['head'](d,m,z,deleted-{q}) for q in (q0,q1,q2)]
    L=1<<(6*d).bit_length()
    slope=MODULO(q2**7*(Atarget-Aref),q2)
    numerator=-L*MODULO(q2**7*Aref,q2)*pow(slope,-1,q2)%q2
    B0=Aref+F(numerator,L)*(Atarget-Aref)
    B1=B0+(Awit-Aref)/L
    assert numerator+1<L and B0!=B1
    assert all(MODULO(q2**7*A,q2)==0 for A in (B0,B1))
    target=(17,29,41)
    old=[-mix['valuation'](B0,q) for q in target]
    assert old==[14,7,7]
    final,c=mix['mixing'](B0,B1,tuple((q,1) for q in target))
    new=[-mix['valuation'](final,q) for q in target]
    assert all(y<=x-1 for x,y in zip(old,new)) and mix['valuation'](final,q2)>=-6
    assert MODULO(p**7*final,p)==p-1 and 0<=c<1
    print('Direct same-degree mixture, target depths',old,'to',new,
          'and auxiliary depth at 311',-mix['valuation'](final,q2),flush=True)


def check_carry_strip():
    d,N,q,twist=199,49,17,1
    D={53,67,71,79,101,149,193}
    lo,hi=d%q,N%q
    safe,exceptional=193,149
    assert not lo<safe%q<=hi and lo<exceptional%q<=hi
    variants=[]
    for restored in (None,safe,exceptional):
        deleted=D-{restored}
        K=tuple(k for k in range(1,d+1) if k not in deleted)
        _,Q,U,den=GUARD['sparse_polynomials'](K,deleted,d,N,twist)
        profile=[tuple(MODULO(F(q**j*v,den),q) for v in values) for j,values in enumerate(Q)]
        moments=[tuple(MODULO(q**l*v,q) for v in ABEL(Q[l:],den)) for l in range(1,8)]
        residue=MODULO(-q**7*FIELD.trace(ABEL(U,den**7)),q)
        variants.append((profile,moments,residue))
    a,b,_=variants
    assert a[0]==b[0]+[FIELD.zero] or a[0]+[FIELD.zero]==b[0]
    assert a[1:]==b[1:]
    print('Carry strip',lo,hi,'full-head residue before, after safe restore, after overlap',
          [v[2] for v in variants],flush=True)


if __name__=='__main__':
    check_windows()
    check_moments()
    check_direct_combination()
    check_carry_strip()
