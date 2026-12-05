"""Exact quotient, CRT, protection, and Abel checks for the small-prime repair."""

from fractions import Fraction as F
from math import comb, prod
from pathlib import Path
from runpy import run_path


folder = Path(__file__).resolve().parent
layer = run_path(str(folder/'zeta7-euler-pure-six-abel-layer-check.py'))
base = run_path(str(folder/'zeta7-euler-phases-six-ten-check.py'))
field = base['Cyclotomic'](6,(1,-1,1))


def convolution(left,right):
    out = [0]*(len(left)+len(right)-1)
    for i,x in enumerate(left):
        for j,y in enumerate(right):
            out[i+j] += x*y
    return out


def local_quotient(r,L,q,h):
    u = (r+(q-1)*(h-1)+q-1)//q
    v = (L-1)//q
    compact = convolution([(-1)**i*comb(u,i) for i in range(u+1)],
                          [comb(u+j-1,j) for j in range(v+1)])
    C = [0]*(q*(len(compact)-1)+1)
    C[::q] = compact
    modulus = q**h
    inverse = [comb(r+j-1,j) for j in range(len(C))]
    full = [entry%modulus for entry in convolution(C,inverse)[:len(C)]]
    deg = len(C)-1-r
    assert not any(full[deg+1:])
    P = full[:deg+1]
    check = convolution([(-1)**i*comb(r,i) for i in range(r+1)],P)
    assert all((left-right)%modulus==0 for left,right in zip(check,C))
    assert all((P[j] if j<len(P) else 0)==inverse[j]%modulus for j in range(L))
    return P


def solve(rows,count,q):
    pivots = []
    rank = 0
    for column in range(count):
        i = next((j for j in range(rank,len(rows)) if rows[j][column]%q),None)
        if i is None:
            continue
        rows[i],rows[rank] = rows[rank],rows[i]
        rows[rank] = [x*pow(rows[rank][column],-1,q)%q for x in rows[rank]]
        for i,row in enumerate(rows):
            if i!=rank:
                rows[i] = [(x-row[column]*y)%q for x,y in zip(row,rows[rank])]
        pivots.append(column)
        rank += 1
    assert rank==len(rows)
    out = [0]*count
    for column,row in zip(pivots,rows):
        out[column] = row[-1]
    return out


def crt(a,mod,b,new):
    return a+mod*((b-a)*pow(mod,-1,new)%new)


def polynomials(kept,d,shifts):
    common = prod(kept)
    degree = len(kept)
    q_num = [field.zero]*(degree+1)
    deleted = set(range(1,d+1))-set(kept)
    power = field.one
    for k,factor in enumerate(shifts):
        for j,coefficient in enumerate(base['shifted_numerator'](d,k,deleted)):
            q_num[j] = field.add(q_num[j],field.scale(power,factor*coefficient))
        power = field.multiply(power,field.omega)
    assert q_num[0]==field.scale(field.one,common)
    inverse = [field.one]
    for j in range(1,7):
        entry = field.zero
        for k in range(1,j+1):
            entry = field.add(entry,field.scale(field.multiply(q_num[k],inverse[j-k]),-common**(k-1)))
        inverse.append(entry)
    quotient = [field.zero]*(degree+7)
    for i,a in enumerate(q_num):
        for j,b in enumerate(inverse):
            product = field.multiply(a,field.scale(b,common**(6-j)))
            quotient[i+j] = field.add(quotient[i+j],product)
    assert quotient[:7]==[field.scale(field.one,common**7)]+[field.zero]*6
    return q_num,quotient[7:],common


def evaluate(coefficients,x):
    row = field.zero
    for item in reversed(coefficients):
        row = field.add(field.scale(row,x),item)
    return row


def abel_trace(coefs,step):
    phase = layer['OMEGA'][step%6]
    a,b = 1-phase[0],-phase[1]
    norm = a*a+a*b+b*b
    inverse = (F(a+b,norm),F(-b,norm))
    ratio = field.multiply(phase,inverse)
    samples = [evaluate(coefs,step*j) for j in range(1,len(coefs)+1)]
    result = 0
    weight = ratio
    while samples:
        result += field.trace(field.multiply(samples[0],weight))
        weight = field.multiply(weight,ratio)
        samples = [field.add(right,field.scale(left,-1)) for left,right in zip(samples,samples[1:])]
    return result


def log_bounds(x):
    z = (x-1)/(x+1)
    assert 0<=z<1
    terms = 100
    lower = 2*sum(z**(2*j+1)/(2*j+1) for j in range(terms))
    upper = lower+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return lower,upper


def real_rate_certificates():
    sigma = F(3,8)
    rows = ((F(1,4),F(11,200),400,276,F(28,100)),
            (F(2,5),F(53,500),4000,2508,F(118,1000)))
    log_two_lower = log_bounds(F(2))[0]
    log_four_thirds_upper = log_bounds(F(4,3))[1]
    for theta,width,power,two_exponent,rate in rows:
        rho = sigma-width
        mu = F(3,4)*theta
        suppression = width*log_bounds((1-rho)/width)[0]+(1-sigma)*log_bounds((1-rho)/(1-sigma))[0]
        low_height = width*log_bounds(sigma/width)[1]+rho*log_bounds(sigma/rho)[1]
        assert suppression>mu>low_height
        a = power*(1-sigma)/2
        b = power*rho/2
        assert a.denominator==b.denominator==1
        a,b = int(a),int(b)
        N = 1024
        for i in range(N):
            j = i+1
            r_num = j*j
            r_den = N*N-N*j+j*j
            s_num = (N-i)**2
            s_den = N*N-N*i+i*i
            assert 2**two_exponent*r_num**a*s_num**b<r_den**a*s_den**b
        assert F(two_exponent,power)*log_two_lower-mu-width*log_four_thirds_upper/2>rate
    print(f'{len(rows)} exact larger-prime-range real-rate certificates')


def check():
    cases = ((43,(5,11)),(67,(3,5,7)),(83,(3,7,13)),(101,(3,5,11)))
    branches = values = protect = 0
    for p,targets in cases:
        d,kept,deleted = layer['roots'](p)
        R,L = 3*d//8-1,4
        bad = [k for k in range(L,R+1) if k+p in deleted]
        data = [(q,layer['depth_bound'](kept,q)[0]) for q in targets]
        B = max(len(bad),*((q-1)*h for q,h in data))
        r = R-L-B
        assert r>0
        base_coeffs = [(-1)**j*comb(r,j) for j in range(r+1)]
        low = [comb(r+j-1,j) for j in range(L)]
        low_shift = convolution(base_coeffs,low)
        rows = [[base_coeffs[k-L-j] if 0<=k-L-j<=r else 0 for j in range(B+1)]
                +[-low_shift[k] if k<len(low_shift) else 0] for k in bad]
        high = solve(rows,B+1,p)
        mod = p
        for q,h in data:
            assert h>0 and all(j%q for j in deleted)
            local = local_quotient(r,L,q,h)
            for j,c in enumerate(high):
                k = j+L
                high[j] = crt(c,mod,local[k] if k<len(local) else 0,q**h)
            mod *= q**h
        shifts = convolution(base_coeffs,low+high)
        assert shifts[:L]==[1]+[0]*(L-1)
        assert all(shifts[k]%p==0 for k in bad)
        q_num,quotient,common = polynomials(kept,d,shifts)
        head = F(-abel_trace(quotient,1),common**7)
        assert base['modulo'](p**7*head,p)==p-1
        protect += 1
        for q,h in data:
            assert all(c%q**h==0 for k,c in enumerate(shifts) if k%q)
            e = 0
            while q**(e+1)<=d:
                e += 1
            for z in range(len(q_num)):
                assert all(F(x,common).denominator%q!=0 for x in evaluate(q_num,q*z))
                assert all(F(q**(7*(e+1))*x,common**7).denominator%q!=0
                           for x in evaluate(quotient,q*z))
                values += 1
            zero = F(-abel_trace(quotient,q),common**7)
            assert (q**(7*(e+1))*zero).denominator%q!=0
            branches += 1
    print(f'{protect} exact protected heads, {branches} zero-class Abel sums, {values} local evaluations')


if __name__=='__main__':
    check()
    real_rate_certificates()
