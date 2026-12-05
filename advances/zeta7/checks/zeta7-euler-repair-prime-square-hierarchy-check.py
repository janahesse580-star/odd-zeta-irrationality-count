"""Exact Cauchy, compact-coordinate, and moment checks for the q² hierarchy."""

from fractions import Fraction
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).parent
LOCAL = run_path(str(HERE / 'zeta7-euler-pure-six-four-block-two-digit-check.py'))
MOMENT = run_path(str(HERE / 'zeta7-euler-repair-dual-moments-check.py'))
OLD, FIELD = (LOCAL[key] for key in ('OLD', 'FIELD'))


def mod(value, modulus):
    value = Fraction(value)
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def nullspace(matrix, prime):
    row_count, column_count = len(matrix), len(matrix[0])
    rows = [[a % prime for a in row] for row in matrix]
    pivots = []
    for column in range(column_count):
        index = len(pivots)
        pivot = next((j for j in range(index, row_count) if rows[j][column]), None)
        if pivot is None:
            continue
        rows[index], rows[pivot] = rows[pivot], rows[index]
        inv = pow(rows[index][column], -1, prime)
        rows[index] = [a * inv % prime for a in rows[index]]
        for j in range(row_count):
            if j != index:
                scale = rows[j][column]
                rows[j] = [(a - scale * b) % prime for a, b in zip(rows[j], rows[index])]
        pivots.append(column)
    result = []
    for free in sorted(set(range(column_count)) - set(pivots)):
        vector = [int(i == free) for i in range(column_count)]
        for i, pivot in enumerate(pivots):
            vector[pivot] = -rows[i][free] % prime
        result.append(vector)
    return result


def compact_weight(k, kept, q):
    modulus = q * q
    same_class = sum(j % q == k % q for j in kept)
    # The zero class has four retained roots and no compact contribution.
    if same_class >= 4:
        return [0] * 6
    assert k % q and 2 <= same_class <= 3
    unit_denominator = prod(j // q if j % q == 0 else j for j in kept)
    initial = q ** (same_class - 2) * pow(unit_denominator, -1, modulus)
    poly = [initial, 0, 0, 0]
    for j in kept:
        a, b = ((j - k) // q, -1) if (j - k) % q == 0 else (j - k, -q)
        poly = [(a * c + b * (poly[i - 1] if i else 0)) % modulus
                for i, c in enumerate(poly)]
    w = OLD['phases'][q % 6]
    w_inv = pow(q, -1, 6)
    phase = FIELD.one
    for _ in range(k * w_inv % 6):
        phase = FIELD.multiply(phase, w)
    raw = [FIELD.multiply((value, 0), phase) for value in poly[1:]]
    # Rewrite the native (1, omega) coordinates in (1, w).
    return [value % modulus for a, b in raw for value in ((a, b) if q % 6 == 1 else (a+b, -b))]


def verify():
    d, p, q, r, L, H = 325, 163, 79, 94, 8, 19
    R, M = L + r + H - 1, H - 1
    modulus = q * q
    slots = range(L, R + 1)
    deleted, kept, *_ = OLD['four_block_data'](d, p, q, r, L, H)
    exceptional = sorted(t for t in range(1, q) if sum(j % q == t for j in deleted) >= 2)
    assert exceptional == [41, 65, 70]
    gammas = {k: Fraction((-1)**r * factorial(r), prod(k-j for j in slots if j != k)) for k in slots}
    for k in slots:
        paired = k - q in slots or k + q in slots
        assert (mod(gammas[k], q) != 0) == paired
        if k + q in slots:
            assert mod(gammas[k] + gammas[k + q], q) == 0
    assert prod(range(r + 1, r + M + 1)) % q
    raw = {k: compact_weight(k, kept, q) for k in slots}
    scaled = {k: [mod(gammas[k], modulus)*v % modulus for v in raw[k]] for k in slots}
    second = OLD['second']
    unit = pow(second['prod_unit_mod'](kept, q, modulus), -1, modulus)
    for k in slots:
        numerators = second['numerator'](kept, k, q, q**4, 4)[1:]
        assert all(value % modulus == 0 for value in numerators)
        comparison = [entry % modulus for value in numerators
                      for entry in FIELD.multiply(OLD['phases'][k % 6], (unit*(value//modulus), 0))]
        assert raw[k] == comparison  # q=79, so w=omega.

    def psi(k, j):
        return prod(k - x for x in slots if x < j or x > j + r)

    total_checks = 0
    for j in range(L, L + H):
        from_cauchy = [0] * 6
        from_convolution = [0] * 6
        for k in slots:
            true_value = (-1)**(k-j)*comb(r, k-j) if 0 <= k-j <= r else 0
            assert gammas[k] * psi(k, j) == true_value
            from_cauchy = [a + psi(k,j)*b for a, b in zip(from_cauchy, scaled[k])]
            from_convolution = [a + true_value*b for a, b in zip(from_convolution, raw[k])]
            total_checks += 1
        assert [a % modulus for a in from_cauchy] == [a % modulus for a in from_convolution]

    # Four shapes from the local proof use (1,w), whereas the stock rows are (1,omega) for q=79.
    _, _, *singletons = LOCAL['matrix_rows']()
    first = [-2, 1, 0, -1, 0, 0]
    low = nullspace(singletons, q)
    assert len(low) == 2 and all(dot(first, lam) % q == 0 for lam in low)
    low.append([q, 0, 0, 0, 0, 0])
    for lam in low:
        weights = {k: dot(lam, scaled[k]) % modulus for k in slots}
        assert all(sum(weights[k] for k in slots if k % q == t) % modulus == 0
                   for t in range(q) if t not in exceptional)
        residues = {t: [k for k in slots if k % q == t] for t in exceptional}
        values = {t: sum(weights[k] for k in indices) for t, indices in residues.items()}
        slopes = {t: sum(weights[k] * ((k - t)//q) for k in indices) for t, indices in residues.items()}
        assert all(value % q == 0 for value in values.values())
        gram = []
        for i in range(M//2+1):
            row = []
            for j in range((M+1)//2+1):
                exponent = i + j
                direct = sum(value * k**exponent for k, value in weights.items()) % modulus
                hermite = sum(values[t]//q * t**exponent +
                               (slopes[t]*exponent*t**(exponent-1) if exponent else 0)
                               for t in exceptional) % q
                assert direct % q == 0 and direct//q == hermite
                row.append(hermite)
            gram.append(row)
        assert MOMENT['mod_rank'](gram, q) <= 2*len(exceptional)
        u = [sum(weight*psi(k,j) for k, weight in weights.items()) % modulus
             for j in range(L, L+H)]
        integer_moments = MOMENT['matrix_moments'](u, r)
        for i, row in enumerate(integer_moments):
            for j, entry in enumerate(row):
                values = [MOMENT['binomial_basis'](k-L,r+M,i) *
                          MOMENT['binomial_basis'](k-L,r+M,j) for k in slots]
                clearing = prod(range(r+1,r+M+1))
                expected = clearing*sum(w*mod(value,modulus) for w,value in zip(weights.values(),values))
                assert entry % modulus == expected % modulus

    observed = set()
    for lam in [[int(i == j) for i in range(6)] for j in range(6)]:
        weights = {k: dot(lam, scaled[k]) % modulus for k in slots}
        effective = {}
        for k, value in weights.items():
            t = k % q
            if t not in exceptional:
                assert value % q == 0
                effective[t] = (effective.get(t, 0) + value//q) % q
        effective = {t: value for t, value in effective.items() if value}
        if not effective:
            continue
        assert any(dot(lam, shape) % q for shape in singletons)

        def killer(x):
            return prod((x-t)**2 for t in exceptional)

        gram = []
        size = min((M-2*len(exceptional))//2+1, len(effective))
        assert size > 0
        for i in range(size):
            row = []
            for j in range(size):
                direct = sum(value*killer(k)*k**(i+j) for k, value in weights.items()) % modulus
                expected = sum(value*killer(t)*t**(i+j) for t, value in effective.items())%q
                assert direct == q*expected
                row.append(expected)
            gram.append(row)
        rank = MOMENT['mod_rank'](gram, q)
        if size == len(effective):
            assert rank == size
        observed.add((len(effective), rank))
    assert max(rank for _, rank in observed) >= 5
    print(f'{total_checks} exact Cauchy values; {len(low)} low characters and singleton ranks {sorted(observed)}')


def verify_rates():
    f = Fraction
    full, narrow = f('.024'), f('.0012')
    assert f('.063') + full == f('.087')
    assert f('.027') + 2*full == f('.075')
    assert max(f('.087'), f('.075'), f('.1165')) == f('.1165')
    lo, hi = f('.2467'), f('.2479')
    lost = (hi-lo)*(1-(f('.348')-(lo+hi)/2)/f('.1014'))
    assert 0 < lost < f('.000009')
    assert f('.004370871') - lost > f('.00435')
    assert 7*full == f('.168') and 7*narrow == f('.0084')
    print(f'Exact height and repair budgets checked; narrow integral loss {lost}')


if __name__ == '__main__':
    verify()
    verify_rates()
