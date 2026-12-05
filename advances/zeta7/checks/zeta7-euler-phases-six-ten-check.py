"""Exact arithmetic and a rational real-axis certificate for orders six and ten."""

from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm, prod


class Cyclotomic:
    def __init__(self, order, polynomial):
        self.order = order
        self.polynomial = polynomial
        self.size = len(polynomial)-1
        self.zero = (0,)*self.size
        self.one = (1,)+(0,)*(self.size-1)
        self.omega = (0, 1)+(0,)*(self.size-2)
        inverse = tuple(sum(polynomial[k+1:]) for k in range(self.size))
        self.v = self.multiply(self.omega, inverse)
        trace_weights = {
            6: (2, 1),
            10: (4, 1, -1, 1),
        }
        self.trace_weights = trace_weights[order]

    def add(self, left, right):
        return tuple(a+b for a, b in zip(left, right))

    def scale(self, row, factor):
        return tuple(factor*c for c in row)

    def multiply(self, left, right):
        result = [0]*(2*self.size-1)
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                result[i+j] += a*b
        for k in range(len(result)-1, self.size-1, -1):
            for i, coefficient in enumerate(self.polynomial[:-1]):
                result[k-self.size+i] -= result[k]*coefficient
        return tuple(result[:self.size])

    def trace(self, row):
        return sum(a*b for a, b in zip(self.trace_weights, row))


def shifted_numerator(d, k, deleted):
    result = [1]
    for j in range(1, d+1):
        if j in deleted:
            continue
        out = [0]*(len(result)+1)
        for i, a in enumerate(result):
            out[i] += (j-k)*a
            out[i+1] -= a
        result = out
    return result


def exact_component(d, r, field, deleted=(), coefficients=None):
    common = prod(j for j in range(1, d+1) if j not in deleted)
    degree = d-len(deleted)
    q = [field.zero]*(degree+1)
    power = field.one
    if coefficients is None:
        coefficients = [(-1)**k*comb(r, k) for k in range(r+1)]
    for k, factor in enumerate(coefficients):
        for j, coefficient in enumerate(shifted_numerator(d, k, deleted)):
            q[j] = field.add(q[j], field.scale(power, factor*coefficient))
        power = field.multiply(power, field.omega)
    assert q[0] == field.scale(field.one, common)

    scaled_inverse = [field.one]
    for j in range(1, 7):
        entry = field.zero
        for k in range(1, j+1):
            term = field.multiply(q[k], scaled_inverse[j-k])
            entry = field.add(entry, field.scale(term, -common**(k-1)))
        scaled_inverse.append(entry)
    inverse = [field.scale(a, common**(6-j)) for j, a in enumerate(scaled_inverse)]
    product = [field.zero]*(degree+7)
    for i, a in enumerate(q):
        for j, b in enumerate(inverse):
            product[i+j] = field.add(product[i+j], field.multiply(a, b))
    assert product[:7] == [field.scale(field.one, common**7)]+[field.zero]*6
    quotient = product[7:]

    row = []
    for x in range(1, len(quotient)+1):
        value = field.zero
        for coefficient in reversed(quotient):
            value = field.add(field.scale(value, x), coefficient)
        row.append(value)
    trace = 0
    power = field.v
    while row:
        trace += field.trace(field.multiply(row[0], power))
        power = field.multiply(power, field.v)
        row = [field.add(b, field.scale(a, -1)) for a, b in zip(row, row[1:])]
    return F(-trace, common**7)


def certificate():
    vertex = F(81, 100)
    for i in range(1024):
        a, b = F(i, 1024), F(i+1, 1024)
        c = min(b, max(a, vertex))
        denominator = 1-2*vertex*c+c*c
        assert 2**14*b**69*(1-a)**31 < denominator**50, i


def modulo(value, p):
    return value.numerator*pow(value.denominator, -1, p)%p


def verify_sparse():
    six = Cyclotomic(6, (1, -1, 1))
    ten = Cyclotomic(10, (1, -1, 1, -1, 1))
    tested = 0
    for d, r, primes in [(20, 5, (7, 11, 13, 17, 19)), (32, 8, (11, 13, 17, 19, 23, 29, 31))]:
        deleted = {j for p in primes for j in range(p, d+1, p)}
        assert min(deleted) > r
        head = 2*exact_component(d, r, six, deleted)-exact_component(d, r, ten, deleted)
        for p in primes:
            assert head.denominator % p != 0
            tested += 1
    assert sum(F(3, 5)**j/factorial(j) for j in range(6)) > F(44, 25)
    assert F(69, 200)*F(19, 44) > F(96, 1000)
    return tested


def phase_prefix_trace(field, p, a):
    powers = [field.one]
    for _ in range(1, field.order):
        powers.append(field.multiply(powers[-1], field.omega))
    numerator = field.add(field.one, field.v)
    value = field.zero
    for i, coefficient in enumerate(numerator):
        value = field.add(value, field.scale(powers[(a+i*p)%field.order], coefficient))
    return field.trace(value)


def verify_sparse_witness():
    six = Cyclotomic(6, (1, -1, 1))
    ten = Cyclotomic(10, (1, -1, 1, -1, 1))
    tested = 0
    for d, r, p, other_primes in [(49, 15, 17, ()), (55, 17, 19, (37,)),
                                   (90, 27, 31, (59, 61)), (108, 33, 37, (71, 73))]:
        b = d-2*p
        assert r <= b < p
        for a in range(b+1, p):
            phase = 2*phase_prefix_trace(six, p, a)-phase_prefix_trace(ten, p, a)
            if phase % p == 0:
                continue
            deleted = {a, a+p, *other_primes}
            retained = [j for j in range(1,d+1) if j not in deleted]
            numerator = prod(j-a for j in retained)
            denominator = prod(j if j%p else j//p for j in retained)
            c = F(numerator, denominator)
            rc = F((-1)**r*factorial(r), prod(a-k for k in range(r+1)))
            predicted = modulo(-F(127,64)*c*rc*phase, p)
            head = 2*exact_component(d, r, six, deleted)-exact_component(d, r, ten, deleted)
            assert modulo(p**8*head, p) == predicted != 0, (d, r, p, a, phase, predicted)
            tested += 1
            break
    assert tested >= 3
    return tested


def covered_prime_coefficients(r, p, deleted, power=1):
    modulus = p**power
    m = len(deleted)
    degree = r+m
    bad = sorted({j%p for j in deleted if 1 <= j%p <= degree})
    indices = bad+[k for k in range(1,degree+1) if k not in bad][:m-len(bad)]

    def term(j):
        return (-1)**j*comb(r, j) if 0 <= j <= r else 0

    matrix = [[term(k-j)%modulus for j in range(1, m+1)]+[-term(k)%modulus] for k in indices]
    for j in range(m):
        pivot = next(i for i in range(j, m) if matrix[i][j]%p)
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        inverse = pow(matrix[j][j], -1, modulus)
        matrix[j] = [x*inverse%modulus for x in matrix[j]]
        for i, row in enumerate(matrix):
            if i == j:
                continue
            scale = row[j]
            matrix[i] = [(a-scale*b)%modulus for a, b in zip(row, matrix[j])]
    p_coefficients = [1]+[row[-1] for row in matrix]
    coefficients = [sum(p_coefficients[j]*term(k-j) for j in range(m+1)) for k in range(degree+1)]
    assert coefficients[0] == 1
    assert all(coefficients[k]%modulus == 0 for k in bad)
    return coefficients


def verify_wide_sparse(all_larger=False):
    six = Cyclotomic(6, (1, -1, 1))
    ten = Cyclotomic(10, (1, -1, 1, -1, 1))
    verified = 0
    sparse_primes = 0
    samples = [(48, 2, 17), (64, 3, 23), (90, 7, 31)] if all_larger else [(48, 5, 17), (64, 5, 23), (90, 10, 31)]
    for d, r, p in samples:
        threshold = p if all_larger else d//2
        large_primes = [j for j in range(threshold+1,d+1) if all(j%k for k in range(2,isqrt(j)+1))]
        deleted_roots = {j for q in large_primes for j in range(q,d+1,q)}
        b = d-2*p
        assert r+len(deleted_roots) < b < p
        coefficients = covered_prime_coefficients(r, p, deleted_roots, power=2 if all_larger else 1)
        for a in range(b+1, p):
            phase = 2*phase_prefix_trace(six, p, a)-phase_prefix_trace(ten, p, a)
            ratio = sum(F(c, a-k) for k,c in enumerate(coefficients))
            if phase%p == 0 or modulo(ratio,p) == 0:
                continue
            deleted = {a, a+p, *deleted_roots}
            retained = [j for j in range(1,d+1) if j not in deleted]
            c = F(prod(j-a for j in retained), prod(j if j%p else j//p for j in retained))
            predicted = modulo(-F(127,64)*c*ratio*phase, p)
            head = 2*exact_component(d, r, six, deleted, coefficients)-exact_component(d, r, ten, deleted, coefficients)
            assert modulo(p**8*head, p) == predicted != 0
            assert all(head.denominator%q for q in large_primes)
            verified += 1
            sparse_primes += len(large_primes)
            break
    assert verified == 3
    return verified, sparse_primes


def verify():
    six = Cyclotomic(6, (1, -1, 1))
    ten = Cyclotomic(10, (1, -1, 1, -1, 1))
    coefficient = F(63, 64)*(2*F(728, 729)-F(15624, 15625))
    assert coefficient > 0
    cases = []
    for d, r, primes in [(20, 5, (7, 11, 13)), (32, 7, (11, 17, 19)), (37, 10, (13, 19, 23))]:
        head = 2*exact_component(d, r, six)-exact_component(d, r, ten)
        assert (lcm(*range(1, d+1))**7*head).denominator == 1
        for p in primes:
            q, b = divmod(d, p)
            assert p > r and b >= r and p*p > d and q in (1, 2)
            observed = modulo(p**7*head, p)
            expected = modulo(F(-127, 64) if q == 2 else F(0), p)
            assert observed == expected, (d, r, p, observed, expected)
            cases.append((d, r, p, observed))

    certificate()
    log_two_lower = 2*sum(F(1, 3**(2*j+1)*(2*j+1)) for j in range(3))
    assert F(14, 100)*log_two_lower > F(96, 1000) > F(49, 600)
    log_five_lower = 2*sum(F(2, 3)**(2*j+1)/(2*j+1) for j in range(8))
    assert log_five_lower > F(8, 5)
    previous_phase_rate = (1-F(43, 4000)+F(1, 800))*F(2, 5)
    assert previous_phase_rate-(F(1, 2)+F(1, 2000)-F(19, 100))-F(1, 1600) > F(85, 1000)
    return coefficient, cases, 1024, verify_sparse(), verify_sparse_witness(), verify_wide_sparse(), verify_wide_sparse(all_larger=True)


if __name__ == '__main__':
    print('Target, local cases, real-axis cells, sparse integral primes, sparse witnesses, full outer, above witness:', verify())
