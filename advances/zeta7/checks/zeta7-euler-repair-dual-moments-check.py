"""Check the integer moment transform and local ranks on the exact five-band kernel."""

from fractions import Fraction as F
from math import comb,prod
from pathlib import Path
from runpy import run_path


JOINT = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-five-band-joint-check.py')))
TRIPLE,BETA,LOW = (JOINT[key] for key in ('TRIPLE','BETA','LOW'))


def forward(values, count):
    for _ in range(count):
        values = [b-a for a,b in zip(values,values[1:])]
    return values[0]


def psi(a,x,r,M):
    return prod(x-i for i in range(a))*prod(x-j for j in range(r+a+1,r+M+1))


def identity_checks():
    count = 0
    for r in range(1,12):
        for M in range(1,13):
            for x in (-11,2,7,r+M,RATIONAL):
                values = [psi(a,x,r,M) for a in range(M+1)]
                for j in range(M+1):
                    expected = prod(range(r+1,r+j+1))*prod(x-i for i in range(r+j+1,r+M+1))
                    assert forward(values,j)==expected
                    count += 1
    return count


RATIONAL = F(13,5)


def support_nodes(d,p,q,r,L,R,kept,deleted):
    block = d//q
    if block == 2:
        nodes = [t for t in range(1,q)
                 if sum(j not in deleted for j in range(t,d+1,q))==1]
    elif block == 3:
        _,first,second = BETA['BLOCK']['column_form'](d,r,q,R,L,kept,deleted)
        nodes = sorted(set(first)|{t for t in second if t>=L})
    elif block == 4:
        nodes = [t for t in range(max(L,d-4*q+1),R-q+1)
                 if t+2*q in deleted and t+3*q in deleted]
    else:
        _,_,shapes = LOW['geometry'](d,p,q,R,block-4)
        nodes = [t for kind,t,_,_ in shapes if kind=='high' or t>=L]
    assert len(nodes)==len(set(nodes)) and nodes
    return nodes


def binomial_basis(x,c,i):
    return F(prod(x-c+k for k in range(i)),prod(range(1,i+1)))


def mod(value,q):
    return value.numerator*pow(value.denominator,-1,q)%q


def matrix_moments(numerator,r):
    M = len(numerator)-1
    c = r+M
    cleared = [comb(c,s)*forward(numerator,M-s) for s in range(M+1)]
    matrix = []
    for i in range(M//2+1):
        row = []
        for j in range((M+1)//2+1):
            values = [(-1)**(i+j)*comb(a,i)*comb(a,j) for a in range(i+j+1)]
            conversion = [(-1)**s*forward(values,s) for s in range(i+j+1)]
            row.append(sum(a*b for a,b in zip(conversion,cleared)))
        matrix.append(row)
    return matrix


def mod_rank(matrix,q):
    rows = [[a%q for a in row] for row in matrix]
    rank = 0
    for column in range(len(rows[0])):
        pivot = next((j for j in range(rank,len(rows)) if rows[j][column]),None)
        if pivot is None:
            continue
        rows[rank],rows[pivot] = rows[pivot],rows[rank]
        inverse = pow(rows[rank][column],-1,q)
        for j in range(rank+1,len(rows)):
            factor = rows[j][column]*inverse%q
            rows[j] = [(a-factor*b)%q for a,b in zip(rows[j],rows[rank])]
        rank += 1
    return rank


def determinant(matrix):
    rows = [list(map(F,row)) for row in matrix]
    value = F(1)
    for i in range(len(rows)):
        pivot = next((j for j in range(i,len(rows)) if rows[j][i]),None)
        if pivot is None:
            return 0
        if pivot!=i:
            rows[i],rows[pivot] = rows[pivot],rows[i]
            value = -value
        value *= rows[i][i]
        for j in range(i+1,len(rows)):
            factor = rows[j][i]/rows[i][i]
            rows[j] = [a-factor*b for a,b in zip(rows[j],rows[i])]
    assert value.denominator==1
    return value.numerator


def actual_rows():
    d,p,r,L,H,deleted,_,data = JOINT['finite_case']()
    R = r+L+H-1
    M = H-1
    c = r+M
    clearing = prod(range(r+1,c+1))
    kept = [j for j in range(1,d+1) if j not in deleted]
    Q = prod(q for q,_,_ in data.values())
    u = [0]*H
    evaluations = {}
    row_count = 0
    for q,_,_ in data.values():
        assert clearing%q
        nodes = support_nodes(d,p,q,r,L,R,kept,deleted)
        columns,_ = JOINT['local_condition'](d,p,q,r,L,R,kept,deleted)
        interpolation = [[psi(a,t-L,r,M)%q for t in nodes] for a in range(H)]
        mixtures = [0]*len(nodes)
        column_mixture = [0]*H
        for k,row in enumerate(zip(*columns),1):
            weights = TRIPLE['solve']([coefficients+[value] for coefficients,value in zip(interpolation,row)],q,len(nodes))
            assert all(sum(a*b for a,b in zip(weights,line))%q==value%q
                       for line,value in zip(interpolation,row))
            mixtures = [(a+k*b)%q for a,b in zip(mixtures,weights)]
            column_mixture = [(a+k*b)%q for a,b in zip(column_mixture,row)]
            row_count += 1
        evaluations[q] = nodes,mixtures
        factor = (Q//q)*pow(Q//q,-1,q)
        u = [a+factor*b for a,b in zip(u,column_mixture)]

    u = [(a+Q//2)%Q-Q//2 for a in u]
    matrix = matrix_moments(u,r)
    for q,(nodes,weights) in evaluations.items():
        for i,row in enumerate(matrix):
            for j,value in enumerate(row):
                expected = clearing*sum(weight*mod(binomial_basis(t-L,c,i),q)*mod(binomial_basis(t-L,c,j),q)
                                        for t,weight in zip(nodes,weights))
                assert value%q==expected%q
        assert mod_rank(matrix,q)<=sum(x!=0 for x in weights)

    checked = 0
    for k in range(1,min(map(len,[matrix,matrix[0]]))+1):
        value = determinant([row[:k] for row in matrix[:k]])
        divisor = prod(q**max(0,k-len(nodes)) for q,(nodes,_) in evaluations.items())
        assert value%divisor==0
        checked += 1
    return row_count,len(evaluations),checked


if __name__=='__main__':
    identities = identity_checks()
    rows,primes,minors = actual_rows()
    a,b,lo,hi = F(348,1000),F(3,8),F(68,1000),F(138,1000)
    constant = (b-a)*(3*(a+b)/2-1)
    assert constant==F(4563,2000000)
    assert hi-lo>2*constant/lo and hi<F(1545,10000)
    print(f'{identities} Newton identities, {rows} actual rows, {primes} combined local ranks, {minors} exact minors.')
