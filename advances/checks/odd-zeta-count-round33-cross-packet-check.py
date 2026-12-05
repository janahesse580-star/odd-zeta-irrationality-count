"""Exact checks of the integral complementary evaluation identity."""

from fractions import Fraction as F
from math import gcd
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name("odd-zeta-count-round29-packets-check.py")))
modular, valuation = BASE["modular"], BASE["valuation"]


def pivots(source, p, precision, column_limit=None):
    values = [row[:] for row in source]
    modulus = p**precision
    width = len(values[0])
    limit = width if column_limit is None else column_limit
    permutation = list(range(width))
    divisors = []
    for i in range(min(len(values),limit)):
        exponent,row,col = min((valuation(values[r][c],p,precision),r,c)
                               for r in range(i,len(values)) for c in range(i,limit))
        assert exponent < precision, (p,precision,i)
        divisors.append(exponent)
        values[i],values[row] = values[row],values[i]
        permutation[i],permutation[col] = permutation[col],permutation[i]
        for line in values:
            line[i],line[col] = line[col],line[i]
        factor = p**exponent
        inverse = pow(values[i][i]//factor,-1,modulus//factor)
        for line in values[i+1:]:
            multiplier = line[i]//factor*inverse
            line[i] = 0
            for k in range(i+1,width):
                line[k] = (line[k]-multiplier*values[i][k]) % modulus
    return divisors,values,permutation


def evaluation(nodes, degree, p, precision):
    modulus = p**precision
    result = []
    for y,form in nodes:
        y = modular(y,modulus)
        form = [modular(x,modulus) for x in form]
        result.append([pow(y,j,modulus)*x % modulus for j in range(degree+1) for x in form])
    return result


def complementary(nodes, degree, p):
    size = len(nodes)
    u = len(nodes[0][1])
    full_width = size*u
    precision = 25
    different_forms = []
    for y,form in nodes:
        pos = next(j for j,entry in enumerate(form) if modular(entry,p))
        for j in range(u):
            if j != pos:
                slots = [F(0)]*u
                slots[j] = F(1)
                slots[pos] = -form[j]/form[pos]
                different_forms.append((y,slots))
    full = evaluation(different_forms,size-1,p,precision)
    low_width = u*(size-degree-1)
    divisors,values,_ = pivots([row+row[:low_width] for row in full],p,precision,full_width)
    available_precision = precision-max(divisors)
    reduced_modulus = p**available_precision
    relative = []
    for exponent,row in zip(divisors,values):
        factor = p**exponent
        assert all(x % factor == 0 for x in row)
        relative.append([(x//factor) % reduced_modulus for x in row[full_width:]])
    relative_exp,_,_ = pivots(relative,p,available_precision)
    return [x for x in relative_exp if x]


def verify(nodes, degree, p, expected=None):
    size = len(nodes)
    u = len(nodes[0][1])
    full_width = u*(degree+1)
    precision = 25
    actual,_,_ = pivots(evaluation(nodes,degree,p,precision),p,precision)
    local = []
    for residue in {modular(y,p) for y,_ in nodes}:
        packet = [(y,form) for y,form in nodes if modular(y,p) == residue]
        local.extend(pivots(evaluation(packet,len(packet)-1,p,precision),p,precision)[0])

    full,values,order = pivots(evaluation(nodes,size-1,p,precision),p,precision)
    assert full == sorted(local)
    reduced_precision = precision-max(full)
    reduced_modulus = p**reduced_precision
    positions = [col for col,original_col in enumerate(order) if original_col < full_width]
    projected = [[(row[col]//p**exponent) % reduced_modulus for col in positions]
                 for exponent,row in zip(full,values)]
    excess,_,_ = pivots(projected,p,reduced_precision)
    nonzero = [x for x in excess if x]
    assert sum(actual) == sum(local)+sum(excess)
    assert nonzero == complementary(nodes,degree,p)
    if expected is not None:
        assert nonzero == expected
    print(f"p={p}, rows={size}, directions={u}, D={degree}: local={sum(local)}; cross layers={nonzero}")


def roots(n,scales,exponents):
    directions = BASE["directions"](scales,exponents)
    return [(F(j,d)**2,directions[d]) for d in scales for j in range(1,n*d//2+1)
            if gcd(j,d) == 1 and any(directions[d])]


if __name__ == "__main__":
    for degree in (26,27,28):
        verify(roots(12,tuple(range(2,6)),(3,5)),degree,13,[2] if degree == 26 else [])
    verify(roots(10,tuple(range(2,6)),(3,5)),22,17)
    verify(roots(8,tuple(range(2,7)),(3,5)),17,11)
    verify([(F(i+(11**6 if i == 5 else 0)),(F(1),F(i))) for i in range(2,6)],1,11,[6])
