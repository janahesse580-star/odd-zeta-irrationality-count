"""Check the exact no-delete weights, Gauss recurrence, and finite residual rank."""

from itertools import product
from math import factorial
from pathlib import Path
from runpy import run_path


LOW = run_path(str(Path(__file__).with_name('zeta7-euler-three-full-second-digit-check.py')))
TRIPLE, FIELD, W, ADD, MUL, SCALE = (LOW[n] for n in ('TRIPLE', 'FIELD', 'W', 'ADD', 'MUL', 'SCALE'))
MOD_PRODUCT = TRIPLE['product_mod']


def check():
    # A small partial deletion set leaves room for the cubic guard already at q=101.
    d, p, q, R, L, H = 397, 199, 101, 148, 9, 30
    deleted = {157, 179, 223, 227, 314, 358, 397}
    kept = sorted(set(range(1,d+1))-deleted)
    local = [tuple((j-t)//q for j in kept if j % q == t) for t in range(q)]
    b, u = d-3*q, R-q
    r = R-L-H+1
    assert q<r and L<u<b<q and H>3*len(deleted)
    rows = [('R',t) for t in range(L,L+H)]
    _, _, direction, physical, _ = LOW['local_arithmetic'](kept,local,p,q,r,R,L,rows)

    def d0(t):
        return MOD_PRODUCT((t-a for a in deleted),q)

    def d0_prime(t):
        return sum(MOD_PRODUCT((t-a for a in deleted if a!=k),q) for k in deleted) % q

    def weight(t):
        return MOD_PRODUCT([t-j for j in range(1,L)]+[j-t for j in range(u+1,b+1)],q)

    def harmonic(t):
        return (sum(pow(j,-1,q) for j in range(1,t))-
                sum(pow(j,-1,q) for j in range(1,b-t+1))) % q

    def offset_denominator(t):
        return MOD_PRODUCT((t-v for v in range(L,u+1) if t!=v),q)

    for t in range(L,u):
        lhs = (t-L+1)*(b-t)*weight(t+1)
        rhs = t*(u-t)*weight(t)
        assert (lhs-rhs) % q == 0
        lhs = (t-L+1)*weight(t+1)*((b-t)*harmonic(t+1)-1)
        rhs = (u-t)*weight(t)*(t*harmonic(t)+1)
        assert (lhs-rhs) % q == 0

    norm = (-1)**(u+len(deleted))*pow(TRIPLE['unit_denominator'](kept,q),-1,q)
    global_phase = ADD(FIELD.one,SCALE(W[q % 6],-1,q),q)
    results = []
    for power in range(H-3*len(deleted)):
        P = direction({('R',t): d0(t)**3*pow(t,power,q)*pow(offset_denominator(t),-1,q)
                       for t in range(L,L+H)})
        target = [FIELD.zero,FIELD.zero]
        for t in range(L,u+1):
            common = SCALE(MUL(global_phase,W[t % 6],q),norm*weight(t)*pow(t,power,q),q)
            local_weights = (d0(t)**2,d0(t)**2*harmonic(t)-d0(t)*d0_prime(t))
            target = [ADD(a,SCALE(common,w,q),q) for a,w in zip(target,local_weights)]
        exact = physical(P,1,0,6)[4:]
        assert exact == target
        results.append(sum(target,()))

    def rank(rows):
        data = [[x % q for x in row] for row in rows]
        rr = 0
        for col in range(len(data[0])):
            k = next((j for j in range(rr,len(data)) if data[j][col]),None)
            if k is None:
                continue
            data[rr],data[k] = data[k],data[rr]
            inverse = pow(data[rr][col],-1,q)
            for j in range(rr+1,len(data)):
                a = data[j][col]*inverse
                data[j] = [(x-a*y) % q for x,y in zip(data[j],data[rr])]
            rr += 1
        return rr

    assert rank(results)==4
    hankel_ranks = []
    for coefficients in product(range(2),repeat=4):
        if not any(coefficients):
            continue
        moments = [sum(x*y for x,y in zip(a,coefficients)) % q for a in results]
        hankel_ranks.append(rank([[moments[i+j] for j in range(5)] for i in range(5)]))
    assert min(hankel_ranks)>=4
    print('q',q,'guarded moments',len(results),'coordinate rank',rank(results),
          '15 Hankel ranks',hankel_ranks)

    modulus=q*q
    norm_exact = norm*(-1)**(r-q)*factorial(r-q)%q
    raw_w=tuple(c % q for c in W[q % 6])
    low_factor=ADD((-6,0),SCALE(raw_w,2,q),q)
    more=[]
    for degree in range(H-3*len(deleted)-1):
        coordinates=[]
        for t in range(L,L+H):
            def entry(j):
                return MOD_PRODUCT((t-k for k in range(L,R+1) if not j<=k<=j+r),modulus)
            target=t*MOD_PRODUCT((t-a for a in deleted),modulus)**3*pow(t,degree,modulus)
            target-=sum(g*entry(j) for j,g in zip(range(L,t),coordinates))
            coordinates.append(target*pow(entry(t),-1,modulus)%modulus)
        P=[0]*L+coordinates
        actual=physical(P,1,1,6)
        assert all(c % q==0 for c in actual[3])
        low=[FIELD.zero]*3
        for t in range(L,u+1):
            alpha=SCALE(W[t % 6],norm_exact*t*weight(t)*pow(t,degree,q),q)
            components=(SCALE(low_factor,d0(t)**2,q),SCALE(global_phase,d0(t)**2,q),
                        SCALE(global_phase,d0(t)**2*harmonic(t)-d0(t)*d0_prime(t),q))
            low=[ADD(a,MUL(alpha,v,q),q) for a,v in zip(low,components)]
        for t in range(b+1,q):
            alpha=SCALE(W[t % 6],-norm_exact*t*weight(t)*d0(t)**2*pow(t,degree,q),q)
            low[0]=ADD(low[0],alpha,q)
        exact=[tuple(c//q for c in actual[3])]+[tuple(c % q for c in a) for a in actual[4:6]]
        assert exact==low,(degree,exact,low)
        more.append(sum(exact,()))
    assert rank(more)==6
    for t in range(b+1,q-1):
        lhs=(t-L+1)*(b-t)*(t+1)*weight(t+1)
        rhs=(t+1)*(u-t)*t*weight(t)
        assert (lhs-rhs)%q==0
    assert (q*weight(q))%q==0
    print('guarded h3 plus fourth/fifth exact modulo q^2: moments',len(more),'coordinate rank',rank(more))

    H=38
    r=R-L-H+1
    m=q**4
    _,_,_,physical,_=LOW['local_arithmetic'](kept,local,p,q,r,R,L,[])
    norm_exact=norm*(-1)**(r-q)*factorial(r-q)%q
    sixth_rows=[]
    for degree in range(H-4*len(deleted)-1):
        coordinates=[]
        for t in range(L,L+H):
            def entry(j):
                return MOD_PRODUCT((t-k for k in range(L,R+1) if not j<=k<=j+r),m)
            target=t*MOD_PRODUCT((t-a for a in deleted),m)**4*pow(t,degree,m)
            target-=sum(g*entry(j) for j,g in zip(range(L,t),coordinates))
            coordinates.append(target*pow(entry(t),-1,m)%m)
        jets=physical([0]*L+coordinates,1,3,7)
        cube=q**3
        assert ADD(jets[2],ADD(SCALE(jets[3],3*q,cube),SCALE(jets[4],7*q*q,cube),cube),cube)==FIELD.zero
        assert ADD(jets[1],ADD(SCALE(jets[3],-2*q*q,m),SCALE(jets[4],-6*q**3,m),m),m)==FIELD.zero
        predicted=[FIELD.zero]*4
        for t in range(L,u+1):
            if not d0(t):
                continue
            eta=harmonic(t)+sum(pow(a-t,-1,q) for a in deleted)
            squares=(sum(pow(j,-2,q) for j in range(1,t))
                     +sum(pow(j,-2,q) for j in range(1,b-t+1))
                     -sum(pow(a-t,-2,q) for a in deleted))
            xi=(eta*eta-squares)*pow(2,-1,q)%q
            scale=norm_exact*t*weight(t)*pow(t,degree,q)*d0(t)**3
            alpha=SCALE(W[t % 6],scale,q)
            increments=[MUL(alpha,low_factor,q),MUL(alpha,global_phase,q),
                        MUL(alpha,SCALE(global_phase,eta,q),q),
                        MUL(alpha,SCALE(global_phase,xi,q),q)]
            predicted=[ADD(a,v,q) for a,v in zip(predicted,increments)]
        for t in range(b+1,q):
            alpha=SCALE(W[t % 6],-norm_exact*t*weight(t)*d0(t)**3*pow(t,degree,q),q)
            predicted[0]=ADD(predicted[0],alpha,q)
        assert all(c % q==0 for c in jets[3])
        actual=[tuple(c//q%q for c in jets[3])]+[tuple(c%q for c in a) for a in jets[4:7]]
        assert predicted==actual,(degree,predicted,actual)
        sixth_rows.append(sum(actual,()))
    assert rank(sixth_rows)==8
    print('q^3 and q^4 freeze identities and sixth jet: moments',len(sixth_rows),
          'coordinate rank',rank(sixth_rows))

    deleted={157,223,314,397}
    kept=sorted(set(range(1,d+1))-deleted)
    local=[tuple((j-t)//q for j in kept if j % q==t) for t in range(q)]
    _,_,_,physical,_=LOW['local_arithmetic'](kept,local,p,q,r,R,L,[])
    norm=(-1)**(u+len(deleted)+r-q)*factorial(r-q)*pow(
        TRIPLE['unit_denominator'](kept,q),-1,q)%q
    no_delete={}
    for t in range(L,u+1):
        if not d0(t):
            continue
        unit=[1,0,0,0]
        for j in kept:
            if j % q==t:
                continue
            factor=-pow(j-t,-1,q)
            for i in range(3,0,-1):
                unit[i]=(unit[i]+factor*unit[i-1])%q
        no_delete[t]=unit
    seventh_rows=[]
    for degree in range(H-5*len(deleted)-1):
        coordinates=[]
        for t in range(L,L+H):
            def entry(j):
                return MOD_PRODUCT((t-k for k in range(L,R+1) if not j<=k<=j+r),m)
            target=t*MOD_PRODUCT((t-a for a in deleted),m)**5*pow(t,degree,m)
            target-=sum(g*entry(j) for j,g in zip(range(L,t),coordinates))
            coordinates.append(target*pow(entry(t),-1,m)%m)
        G=physical([0]*L+coordinates,1,3,8)
        actual=[tuple(c//q%q for c in G[3])]+[tuple(c%q for c in a) for a in G[4:8]]
        predicted=[FIELD.zero]*5
        for t,unit in no_delete.items():
            alpha=SCALE(W[t % 6],norm*t*weight(t)*pow(t,degree,q)*d0(t)**4,q)
            values=[MUL(alpha,low_factor,q)]+[MUL(alpha,SCALE(global_phase,u,q),q) for u in unit]
            predicted=[ADD(a,b,q) for a,b in zip(predicted,values)]
        for t in range(b+1,q):
            alpha=SCALE(W[t % 6],-norm*t*weight(t)*d0(t)**4*pow(t,degree,q),q)
            predicted[0]=ADD(predicted[0],alpha,q)
        assert all(c%q==0 for c in G[3])
        assert predicted==actual,(degree,predicted,actual)
        seventh_rows.append(sum(actual,()))
    assert rank(seventh_rows)==10
    print('guarded seventh jet: moments',len(seventh_rows),'coordinate rank',rank(seventh_rows))


if __name__ == '__main__':
    check()
