"""Check compact squared-node cardinal polynomials and triangular interpolation."""

from fractions import Fraction as F
from math import gcd


def valuation(x, p):
    if not x:
        return float("inf")
    num, den = abs(x.numerator), x.denominator
    length = 0
    while num % p == 0:
        num //= p
        length += 1
    while den % p == 0:
        den //= p
        length -= 1
    return length


def polynomial_product(left, right):
    answer = [F(0)]*(len(left)+len(right)-1)
    for i,a in enumerate(left):
        for j,b in enumerate(right):
            answer[i+j] += a*b
    return answer


def evaluate(coeffs, y):
    result = F(0)
    for coef in reversed(coeffs):
        result = result*y+coef
    return result


def positive_nodes(T, denominators):
    return [(d,F(a,d)) for d in denominators for a in range(1,T*d+1) if gcd(a,d)==1]


def scalar_bound(T, denominators, p):
    height = 2*T*max(denominators)**2
    depth, power = 0, 1
    while power < height:
        depth += 1
        power *= p
    divisors = sum(sum(d%j==0 for j in range(1,d+1)) for d in denominators)
    return 4*(divisors+1)*depth


def cardinals(nodes):
    ys = [x*x for _,x in nodes]
    polys = []
    for i,y in enumerate(ys):
        numerator = [F(1)]
        for j,z in enumerate(ys):
            if j!=i:
                numerator = polynomial_product(numerator,(-z,F(1)))
        divisor = evaluate(numerator,y)
        assert divisor
        polys.append([a/divisor for a in numerator])
    return polys


def needed_exponent(polys,p):
    return max([0]+[-valuation(evaluate(poly,F(x*x)),p)
                    for poly in polys for x in range(2*len(poly)-1)])


def check_scalar(T,denominators,p):
    assert all(d%p for d in denominators)
    nodes = positive_nodes(T,denominators)
    cardinal = cardinals(nodes)
    required = needed_exponent(cardinal,p)
    assert 0<=required<=scalar_bound(T,denominators,p)
    return len(nodes),required


def triangular_case(p,T,groups):
    nodes_by_group = [positive_nodes(T,group) for group in groups]
    cardinals_by_group = [cardinals(nodes) for nodes in nodes_by_group]
    functions = []
    exponents = [1,0,2]
    unit_factors = [[F(1),-F(p*p)], [F(1)], [F(1),F(p*p,4),F(p**4,7 if p!=7 else 8)]]
    total_bound=0
    for i,nodes in enumerate(nodes_by_group):
        coefficients = [F(0)]*len(nodes)
        for j,(d,x) in enumerate(nodes):
            y=x*x
            target = (j+d+i+1)**2
            previous = sum((d+2*k+1)*evaluate(f,y)*evaluate(unit_factors[k],y)
                           for k,f in enumerate(functions))
            scale = p**exponents[i]*evaluate(unit_factors[i],y)
            assert valuation(evaluate(unit_factors[i],y),p)==0
            for l,a in enumerate(cardinals_by_group[i][j]):
                coefficients[l]+=(target-previous)*a/scale
        functions.append(coefficients)
        total_bound+=scalar_bound(T,groups[i],p)+exponents[i]
    needed=needed_exponent(functions,p)
    assert needed<=total_bound
    for i,nodes in enumerate(nodes_by_group):
        for j,(d,x) in enumerate(nodes):
            y=x*x
            value=sum((d+2*k+1)*evaluate(f,y)*evaluate(unit_factors[k],y)
                      for k,f in enumerate(functions[:i]))
            value+=p**exponents[i]*evaluate(functions[i],y)*evaluate(unit_factors[i],y)
            assert value==(j+d+i+1)**2
    print(f"Triangular interpolation at p={p}: {sum(map(len,nodes_by_group))} rows, exponent {needed}.")


if __name__=="__main__":
    cases=((2,(3,5),7),(2,(2,4,5),3),(3,(4,7),5),(4,(2,3,4),7),
           (3,(3,5),2),(4,(4,5),3),(3,(2,3,4,6),5),(5,(5,7),11))
    checked=[check_scalar(*case) for case in cases]
    print(f"Scalar cardinal polynomials: {len(checked)} systems, {sum(r for r,_ in checked)} nodes; "
          f"maximum observed exponent {max(e for _,e in checked)}.")
    triangular_case(3,2,((2,7),(4,),(5,8)))
    triangular_case(5,3,((2,3),(4,7),(6,8)))
