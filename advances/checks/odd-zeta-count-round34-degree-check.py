"""Check degree convexity of p-adically truncated cross-packet length."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name("odd-zeta-count-round33-cross-packet-check.py")))
valuation = BASE["valuation"]


def normalized_rows(nodes, prime, precision):
    size = len(nodes)
    full = BASE["evaluation"](nodes, size-1, prime, precision)
    width = len(full[0])
    exponents, echelon, _ = BASE["pivots"]([row+row for row in full], prime, precision, width)
    return [[entry//prime**power for entry in row[width:]] for power,row in zip(exponents,echelon)]


def capped_smith(rows, prime, cap):
    modulus = prime**cap
    values = [[entry % modulus for entry in row] for row in rows]
    exponents = [cap]*len(values)
    for i in range(min(len(values),len(values[0]))):
        exp,row,col = min((valuation(values[r][c],prime,cap),r,c)
                          for r in range(i,len(values)) for c in range(i,len(values[0])))
        if exp == cap:
            break
        exponents[i] = exp
        values[i],values[row] = values[row],values[i]
        for line in values:
            line[i],line[col] = line[col],line[i]
        factor = prime**exp
        inverse = pow(values[i][i]//factor,-1,modulus//factor)
        for line in values[i+1:]:
            multiplier = line[i]//factor*inverse
            line[i] = 0
            for k in range(i+1,len(line)):
                line[k] = (line[k]-multiplier*values[i][k]) % modulus
    return exponents


def check(nodes, prime, known_degree, known_cross):
    rows = normalized_rows(nodes, prime, 35)
    u = len(nodes[0][1])
    precision = 8
    table = [[precision]*len(nodes)]
    for degree in range(len(nodes)):
        table.append(capped_smith([row[:u*(degree+1)] for row in rows],prime,precision))
        if not any(table[-1]):
            break
    assert sum(table[known_degree+1]) == known_cross
    for k in range(1,precision+1):
        length = [sum(min(k,x) for x in exponents) for exponents in table]
        differences = [a-b for a,b in zip(length,length[1:])]
        assert all(a >= b >= 0 for a,b in zip(differences,differences[1:]))
        assert length[-1] == 0 and all(length[i] > 0 for i in range(len(length)-1))
    print(f"p={prime}, rows={len(nodes)}, cutoff={known_degree}, saturation degree={len(table)-2}, "
          f"cross={known_cross}, checked P≤{precision}.")


if __name__ == "__main__":
    check(BASE["roots"](12,tuple(range(2,6)),(3,5)),13,26,2)
    check(BASE["roots"](10,tuple(range(2,6)),(3,5)),17,22,1)
    check([(F(i+(11**6 if i == 5 else 0)),(F(1),F(i))) for i in range(2,6)],11,1,6)
