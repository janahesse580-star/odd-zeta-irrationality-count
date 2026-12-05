from fractions import Fraction as Q
from math import gcd


def basis_of_kernel(scales, exponents):
    rows = [[Q(m**i - 1) for m in scales] for i in exponents]
    for j in range(len(rows)):
        pivot = next(k for k in range(j, len(rows)) if rows[k][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [x / scale for x in rows[j]]
        for k, row in enumerate(rows):
            if k != j:
                rows[k] = [x - row[j] * y for x, y in zip(row, rows[j])]
    r = len(rows)
    return [tuple(-v[j] for v in rows) + tuple(Q(k == j) for k in range(r, len(scales)))
            for j in range(r, len(scales))]


def directions(scales, exponents):
    basis = basis_of_kernel(scales, exponents)
    return {d: tuple(sum(col[i] for i, m in enumerate(scales) if m % d == 0)
                    for col in basis) for d in scales}


def ranks_in_degree(nodes, directions_for_d, power):
    evaluator = []
    selected_degrees = []
    u = len(next(iter(directions_for_d.values())))
    for degree in range(len(nodes)):
        for col in range(u):
            vector = [z**(power * degree) * directions_for_d[d][col] for z, d in nodes]
            for pivot, earlier in evaluator:
                multiple = vector[pivot]
                vector = [x - multiple*y for x, y in zip(vector, earlier)]
            new_pivot = next((k for k, e in enumerate(vector) if e), None)
            if new_pivot is not None:
                coefficient = vector[new_pivot]
                evaluator.append((new_pivot, [x / coefficient for x in vector]))
                selected_degrees.append(degree)
            if len(evaluator) == len(nodes):
                return selected_degrees
    raise AssertionError('Compressed evaluation must have full row rank')


def modular(value, modulus):
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def valuation(value, p, precision):
    if value == 0:
        return precision
    result = 0
    while value % p == 0:
        value //= p
        result += 1
    return result


def actual_smith(nodes, directions_for_d, polynomial_degree, p, precision):
    modulus = p**precision
    matrix = [[modular(x**(2*k)*c, modulus)
               for k in range(polynomial_degree + 1) for c in directions_for_d[d]]
              for x, d in nodes]
    width = len(matrix[0])
    result = []
    for i in range(len(matrix)):
        exponent, r, c = min((valuation(matrix[r][c], p, precision), r, c)
                             for r in range(i, len(matrix)) for c in range(i, width))
        assert exponent < precision, 'Insufficient modular precision'
        result.append(exponent)
        matrix[i], matrix[r] = matrix[r], matrix[i]
        for row in matrix:
            row[c], row[i] = row[i], row[c]
        power = p**exponent
        inverse = pow(matrix[i][i]//power, -1, modulus//power)
        for row in matrix[i+1:]:
            multiple = row[i]//power*inverse
            for k in range(i, width):
                row[k] = (row[k] - multiple*matrix[i][k]) % modulus
    return result


def compare(n, p, scales, exponents):
    root_directions = directions(scales, exponents)
    packets = {}
    for d in scales:
        for j in range(1, n*d//2+1):
            if gcd(j, d) != 1 or not any(root_directions[d]):
                continue
            x = Q(j, d)
            residue = modular(x, p)
            a = min(residue, p-residue)
            signed_x = x if residue == a else -x
            z = (signed_x-a)/p
            assert z.denominator == d
            packets.setdefault(a, []).append((z, d))

    expected = []
    total_crt_degree = 0
    all_nodes = []
    for a, nodes in packets.items():
        power = 1 if a else 2
        degrees = ranks_in_degree(nodes, root_directions, power)
        expected_packet = [power*degree for degree in degrees]
        original = [(a+p*z, d) for z, d in nodes]
        actual = actual_smith(original, root_directions, len(nodes)-1, p, max(expected_packet)+3)
        assert actual == expected_packet, (n, p, a, actual, expected_packet)
        total_crt_degree += 1 + max(degrees)
        all_nodes.extend(original)
        expected.extend(expected_packet)

    actual = actual_smith(all_nodes, root_directions, total_crt_degree-1, p, max(expected)+3)
    assert actual == sorted(expected), (n, p, actual, expected)
    return len(packets), len(all_nodes), sum(expected)


if __name__ == '__main__':
    for n, p, scales, exponents in [
        (8, 11, range(2, 6), (3,)),
        (10, 13, range(2, 7), (3, 7)),
        (12, 17, range(2, 8), (5, 9, 13)),
        (14, 19, range(2, 8), (5, 7)),
        (16, 23, range(2, 9), (3, 5, 9)),
        (24, 29, range(2, 8), (3, 7, 11)),
    ]:
        print(n, p, compare(n, p, scales, exponents))
