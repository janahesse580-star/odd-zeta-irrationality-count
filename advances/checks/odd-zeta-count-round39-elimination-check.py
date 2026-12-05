"""Exact local direction-lattice checks for actual dense full-grid scales."""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, gcd, prod


CAP_PRIMES = (2, 3, 5, 7, 11, 13)
CAP = F(43, 100)


def scales(bound):
    return tuple(
        m for m in range(2, bound + 1)
        if m * prod((1 - F(1, p) for p in CAP_PRIMES if m % p == 0), start=F(1)) <= CAP * bound
    )


def valuation(value, prime, limit):
    if not value:
        return limit
    answer = 0
    while value % prime == 0:
        answer += 1
        value //= prime
    return answer


def diagonalize(matrix, prime, precision, carried=None):
    """Diagonalize the column lattice, carrying row operations on extra columns."""
    modulus = prime**precision
    mat = [[value % modulus for value in row] for row in matrix]
    extra = [list(row) for row in carried] if carried is not None else None
    rows, cols = len(mat), len(mat[0])
    powers = []
    for k in range(min(rows, cols)):
        best = precision
        for i in range(k, rows):
            for j in range(k, cols):
                value = valuation(mat[i][j], prime, precision)
                if value < best:
                    best, pivot_row, pivot_col = value, i, j
                if best == 0:
                    break
            if best == 0:
                break
        if best == precision:
            break
        mat[k], mat[pivot_row] = mat[pivot_row], mat[k]
        if extra is not None:
            extra[k], extra[pivot_row] = extra[pivot_row], extra[k]
        for row in mat:
            row[k], row[pivot_col] = row[pivot_col], row[k]
        power = prime**best
        inverse_unit = pow(mat[k][k] // power, -1, modulus)
        mat[k] = [(inverse_unit * x) % modulus for x in mat[k]]
        if extra is not None:
            extra[k] = [(inverse_unit * x) % modulus for x in extra[k]]
        assert mat[k][k] == power
        for i in range(k + 1, rows):
            assert mat[i][k] % power == 0
            mul = mat[i][k] // power
            if mul:
                mat[i][k:] = [(x - mul*y) % modulus for x, y in zip(mat[i][k:], mat[k][k:])]
                if extra is not None:
                    extra[i] = [(x - mul*y) % modulus for x, y in zip(extra[i], extra[k])]
        for j in range(k + 1, cols):
            mat[k][j] = 0
        powers.append(best)
    return powers, extra


@lru_cache(None)
def squarefree_divisors(m):
    divisors = {1: 1}
    remaining = m
    for q in range(2, m + 1):
        if remaining % q:
            continue
        divisors.update({q*d: -sign for d, sign in list(divisors.items())})
        while remaining % q == 0:
            remaining //= q
    return tuple(divisors.items())


def jordan(m, i, modulus):
    return sum(sign * pow(m//d, i, modulus) for d, sign in squarefree_divisors(m)) % modulus


def profile(bound, prime, indices, precision, transformed, add_constant=False):
    modulus = prime**precision
    unit_nodes = [m for m in scales(bound) if m % prime]
    own_nodes = [m for m in scales(bound) if m % prime == 0]
    value = jordan if transformed else lambda m, i, M: (pow(m, i, M)-1) % M
    unit = [[value(m, i, modulus) for m in unit_nodes] + ([1] if add_constant else [])
            for i in indices]
    own = [[value(m, i, modulus) for m in own_nodes] for i in indices]
    exponents, carried = diagonalize(unit, prime, precision, own)
    assert len(exponents) == len(indices)
    ceiling = max(exponents)
    divided = [[prime**(ceiling-e) * x % modulus for x in row]
               for e, row in zip(exponents, carried)]
    image, _ = diagonalize(divided, prime, ceiling+1)
    return exponents, sorted((ceiling-e for e in image if e < ceiling), reverse=True), len(own_nodes)


def consecutive_cases():
    total = 0
    for bound, prime, rank, start, step in (
        (400, 31, 121, 3, 1), (400, 31, 130, 3, 1), (400, 31, 125, 5, 1),
        (450, 31, 136, 3, 1), (450, 31, 140, 11, 1), (510, 37, 151, 3, 1),
        (400, 31, 130, 3, 2), (450, 31, 150, 3, 2),
    ):
        half = (prime - 1)//2
        height = ceil(rank/half)
        assert prime*prime > 2*bound
        assert height <= 2*(CAP*bound//prime)-1 < prime-1
        assert gcd(step, prime*half) == 1
        indices = tuple(range(start, start+2*step*rank, 2*step))
        left = profile(bound, prime, indices, height+2, False)
        right = profile(bound, prime, indices, height+2, True)
        assert left == right
        exponents, actual, count = left
        level, top = divmod(rank-1, half)
        top += 1
        expected = [max(level-start-2*step*j-int(j >= top), 0) for j in range(count)]
        assert exponents == [j//half for j in range(rank)]
        assert actual == [e for e in expected if e]
        total += 1
        print(f"B={bound}, p={prime}, r={rank}, i0={start}, step={2*step}: "
              f"E={level}, top={top}, own={count}, exact relative exponents={actual}", flush=True)
    return total


def mixed_cases():
    bound, prime = 200, 23
    height = 2*(CAP*bound//prime)-1
    sets = (
        set(range(3, 55, 2)) | set(range(151, 189, 2)),
        set(range(5, 77, 2)) | {3+j*(prime-1) for j in range(10)},
        set(range(3, 65, 2)) | {3+j*prime*(prime-1) for j in range(3)},
    )
    comparisons = 0
    for index_set in sets:
        indices = sorted(index_set)
        representatives = {}
        for i in indices:
            per_class = representatives.setdefault(i % (prime-1), {})
            if len(per_class) < height:
                per_class.setdefault(i % prime, i)
        good = sorted(i for per_class in representatives.values() for i in per_class.values())
        omitted = len(indices)-len(good)
        full = profile(bound, prime, indices, 30, False)
        assert full == profile(bound, prime, indices, 30, True)
        _, restricted, _ = profile(bound, prime, good, 15, False)
        for t in range(1, max(full[1], default=0)+2):
            allowed = sum(height-1-i >= t for i in good)
            assert sum(e >= t for e in restricted) <= allowed
            assert sum(e >= t for e in full[1]) <= omitted+allowed
            comparisons += 1
        print(f"Mixed indices: jet rank={len(good)}, omitted={omitted}, full={full[1]}, "
              f"good={restricted}", flush=True)
    return comparisons


def finite_step():
    from math import comb

    count = 0
    for p in (7, 11, 19, 31):
        for size in range(2, p):
            n = size-1
            for negative in range(1, size):
                values = [-1]*negative + [1]*(size-negative)
                difference = sum((-1)**(n-j)*comb(n,j)*a for j,a in enumerate(values))
                assert abs(difference) == 2*comb(n-1,negative-1)
                assert difference % p != 0
                count += 1
    return count


def quartic_collision_case():
    bound, prime, rank, start = 300, 61, 95, 1
    quarter = (prime-1)//4
    level, top = divmod(rank-1, quarter)
    top += 1
    assert prime % 4 == 1 and prime**3 > 2*bound**2
    residue_nodes = {}
    for m in (1, *scales(bound)):
        if m % prime:
            residue_nodes.setdefault(pow(m, 4, prime), set()).add(pow(m, 4, prime**2))
    assert len(residue_nodes) == quarter and min(map(len, residue_nodes.values())) >= ceil(rank/quarter)
    indices = list(range(start, start+4*rank, 4))
    actual = profile(bound, prime, indices, 18, True)
    augmented = profile(bound, prime, indices, 18, True, add_constant=True)
    assert actual == profile(bound, prime, indices, 18, False)
    assert augmented == profile(bound, prime, indices, 18, False, add_constant=True)
    assert actual == augmented
    m, other = 11, 60
    assert m*m + other*other == prime**2
    assert m in scales(bound) and other in scales(bound)
    assert pow(m, 4, prime**2) == pow(other, 4, prime**2)
    assert pow(m, start, prime) != pow(other, start, prime)
    _, offsets, count = augmented
    expected = [max(level-start-4*j-int(j >= top), 0) for j in range(count)]
    assert offsets == [e for e in expected if e]
    assert augmented[0] == [j//quarter for j in range(rank)]
    print(f"Quartic collision: p={prime}, minimum local class size={min(map(len, residue_nodes.values()))}, "
          f"augmented={offsets}, original={actual[1]}", flush=True)


def main():
    count = consecutive_cases()
    comparisons = mixed_cases()
    quartic_collision_case()
    print(f"Verified {count} whole static Smith profiles, {comparisons} mixed depth comparisons, "
          f"and {finite_step()} sign-step differences.")


if __name__ == "__main__":
    main()
