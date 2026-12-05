"""Exact finite-field evaluation of the signed complete-block charts."""

from argparse import ArgumentParser
from fractions import Fraction
from math import comb, gcd, prod

import numpy as np


CAP_PRIMES = (2, 3, 5, 7, 11, 13)


def scales_at(bound):
    return [m for m in range(2, bound + 1)
            if 100 * m * prod(q - 1 for q in CAP_PRIMES if m % q == 0)
            <= 43 * bound * prod(q for q in CAP_PRIMES if m % q == 0)]


def totient(m):
    return sum(gcd(a, m) == 1 for a in range(1, m + 1))


def row_reduce(matrix, p, pivot_limit=None):
    a = np.array(matrix, dtype=np.int32, copy=True)
    height, width = a.shape
    pivots = []
    for col in range(width if pivot_limit is None else pivot_limit):
        row = len(pivots)
        options = np.flatnonzero(a[row:, col])
        if not options.size:
            continue
        other = row + int(options[0])
        a[[row, other]] = a[[other, row]]
        a[row, col:] = a[row, col:] * pow(int(a[row, col]), -1, p) % p
        mask = np.flatnonzero(a[:, col])
        mask = mask[mask != row]
        if mask.size:
            a[mask, col:] = (a[mask, col:] - a[mask, col, None] * a[row, col:]) % p
        pivots.append(col)
        if len(pivots) == height:
            break
    return a, pivots


def local_rows(bound, p, n, rank):
    q = (p - 1) // 2
    h, t = divmod(rank, q)
    modulus = p ** (h + 1)
    squares = [s * s for s in range(1, q + 1)]
    scales = scales_at(bound)
    compact = [d for d in scales if d % p]
    own = [d for d in scales if not d % p]
    raw = {m: [] for m in (1, *scales)}
    for m in raw:
        y = m * m
        m_factor = pow(m, n, modulus)
        exterior = [m_factor for _ in squares]
        for rho, _ in enumerate(squares):
            for sigma, node in enumerate(squares):
                if rho != sigma:
                    exterior[rho] = exterior[rho] * pow(y - node, h, modulus) % modulus
        for rho, node in enumerate(squares):
            for j in range(h):
                value = exterior[rho] * pow(y - node, j, modulus) % modulus
                assert value % (p ** j) == 0
                raw[m].append(value // (p ** j) % p)
        shared = m_factor
        for node in squares:
            shared = shared * pow(y - node, h, modulus) % modulus
        for j in range(t):
            value = shared * pow(y, j, modulus) % modulus
            assert value % (p ** h) == 0
            raw[m].append(value // (p ** h) % p)
    jordan = {}
    for m in scales:
        column = np.asarray(raw[m]) - np.asarray(raw[1])
        for d in jordan:
            if m % d == 0:
                column -= jordan[d]
        jordan[m] = column % p
    order = compact + own
    normalized = np.column_stack([jordan[d] for d in order])
    reduced, pivots = row_reduce(normalized, p, pivot_limit=len(compact))
    if len(pivots) < rank:
        return None
    pivot_set = set(pivots)
    free = [col for col in range(len(order)) if col not in pivot_set]
    pivot_row = {col: i for i, col in enumerate(pivots)}
    directions = {}
    for col, d in enumerate(compact):
        if col in pivot_row:
            directions[d] = -reduced[pivot_row[col], free] % p
        else:
            directions[d] = np.array([int(col == k) for k in free], dtype=np.int32)
    return directions, [order[col] for col in free], compact, own


def binomial_table(p, cutoff):
    modulus = p
    while modulus < cutoff:
        modulus *= p
    digit = [[comb(a, b) % p if b <= a else 0 for b in range(p)] for a in range(p)]
    table = np.ones((modulus, cutoff), dtype=np.int32)
    for place in range(modulus.bit_length()):
        base = p ** place
        if base == modulus:
            break
        for z in range(modulus):
            table[z] *= [digit[z // base % p][j // base % p] for j in range(cutoff)]
            table[z] %= p
    return modulus, table


def evaluation_matrix(theta, p, cutoff, chart, max_degree, modulus, table, *, zero_even=False):
    directions, free, compact, own = chart
    own_set = set(own)
    blocks = np.zeros((len(free), cutoff), dtype=np.int32)
    for pos, d in enumerate(free):
        last = max_degree[d] if d in own_set else cutoff
        blocks[pos, :last] = 1
    rows = []
    inverse = {d: pow(d, -1, modulus) for d in compact}
    for d in compact:
        lower = -d - (d * theta.numerator + theta.denominator - 1) // theta.denominator
        for s in range(lower + 1, lower + 2 * d + 1):
            if gcd(d, s) == 1 and (not zero_even or s > 0):
                z = s * inverse[d] % modulus
                values = table[z] + table[-z % modulus] if zero_even else table[z]
                row = blocks * directions[d][:, None] * values
                rows.append(row[blocks != 0] % p)
    assert len(rows) == (1 if zero_even else 2) * sum(totient(d) for d in compact)
    return np.vstack(rows)


def direct_even_corank(p, window, cutoff, chart, max_degree):
    """Bypass all digital charts and evaluate a global even Newton basis."""
    directions, free, compact, own = chart
    own_set = set(own)
    modulus, table = binomial_table(p, cutoff * window)
    physical = np.zeros((len(free), cutoff * window), dtype=np.int32)
    for pos, d in enumerate(free):
        last = max_degree[d] if d in own_set else cutoff
        physical[pos, :last * window:2] = 1
    rows = []
    for d in compact:
        inverse = pow(d, -1, modulus)
        for j in range(1, d * window):
            if gcd(j, d) == 1:
                x = j * inverse % modulus
                values = table[x] + table[-x % modulus]
                row = physical * directions[d][:, None] * values
                rows.append(row[physical != 0] % p)
    matrix = np.vstack(rows)
    _, pivots = row_reduce(matrix, p)
    return len(matrix) - len(pivots)


def rational_weight_certificate(scales, low_index, rank, prime=1009):
    """Try the stronger weighted direction-rank test over an auxiliary field."""
    columns = {}
    for d in scales:
        new = np.array([pow(d, low_index + 2 * j, prime) - 1
                        for j in range(rank)], dtype=np.int32)
        for e in columns:
            if d % e == 0:
                new -= columns[e]
        columns[d] = new % prime
    rows, pivots = row_reduce(np.column_stack(list(columns.values())), prime)
    assert len(pivots) == rank
    free = [j for j in range(len(scales)) if j not in pivots]
    pivot_row = {j: i for i, j in enumerate(pivots)}
    vectors = [-rows[pivot_row[j], free] % prime if j in pivot_row
               else [int(j == h) for h in free] for j in range(len(scales))]
    data = sorted([(totient(d), tuple(map(int, vec))) for d, vec in zip(scales, vectors)],
                  reverse=True)
    total = sum(w for w, _ in data)
    u = len(free)
    bounds = [0] * u

    def include(basis, vector):
        a = list(vector)
        for pivot, b in basis:
            if a[pivot]:
                factor = a[pivot]
                for j in range(pivot, u):
                    a[j] = (a[j] - factor * b[j]) % prime
        pivot = next((j for j, x in enumerate(a) if x), None)
        if pivot is None:
            return basis
        unit = pow(a[pivot], -1, prime)
        return tuple(sorted(basis + ((pivot, tuple(x * unit % prime for x in a)),)))

    def check(start, basis, weight):
        v = len(basis)
        if v == u:
            return
        bounds[v] = max(bounds[v], weight)
        for j in range(start, len(data)):
            w, vector = data[j]
            check(j + 1, include(basis, vector), weight + w)

    check(0, (), 0)
    assert all(u * w <= total * v for v, w in enumerate(bounds)), bounds
    print(f'auxiliary mod-{prime} maximum inactive weights by rank: {bounds}, '
          f'full rank/weight={u}/{total}')


def run(bound, p, cutoff, exhaustive, unrestricted, exponent, direct, weight_certificate):
    scales = scales_at(bound)
    mds_rank = round(0.411136 * bound)
    chart = None
    for rank in range(mds_rank, max(0, mds_rank - 3), -1):
        h = rank // ((p - 1) // 2)
        low_index = max(1, h + 1 + h % 2)
        chart = local_rows(bound, p, low_index, rank)
        if chart:
            break
    if not chart:
        print(f'B={bound}, p={p}: no unit compact pivot in tested normalized charts')
        return
    _, free, compact, own = chart
    total_weight = sum(map(totient, scales))
    if not cutoff:
        cutoff = ((2 * total_weight + len(free) - 1) // len(free)) | 1
    max_degree = {d: cutoff if unrestricted else max(0, cutoff - 2 * totient(d))
                  for d in own}
    modulus, table = binomial_table(p, cutoff)
    endpoints = sorted({Fraction(0), Fraction(1)} | {Fraction(a, d) for d in compact
                                                       for a in range(1, d) if gcd(a, d) == 1})
    intervals = list(zip(endpoints, endpoints[1:]))
    trials = intervals if exhaustive else intervals[::max(1, len(intervals) // 16)]
    samples = [(Fraction(0), Fraction(0), Fraction(0))]
    samples += [((a + b) / 2, a, b) for a, b in trials]
    coranks = set()
    total = Fraction(0)
    window = p ** exponent
    exact_bound = 0
    example = None
    for theta, a, b in samples:
        matrix = evaluation_matrix(theta, p, cutoff, chart, max_degree, modulus, table,
                                   zero_even=theta == 0)
        _, pivots = row_reduce(matrix, p)
        corank = len(matrix) - len(pivots)
        coranks.add(corank)
        total += (b - a) * corank
        if theta == 0:
            exact_bound += 2 * corank
        else:
            lower = a.numerator * window // a.denominator
            upper = (b.numerator * window + b.denominator - 1) // b.denominator
            exact_bound += corank * (upper - lower - 1)
        if example is None or corank > example[1]:
            example = theta, corank
    print(f'B={bound}, p={p}, rank={rank}, i0={low_index}, cutoff={cutoff}, own={own}')
    print(f'chart dimensions={matrix.shape}, tested={len(samples)}/{len(intervals)+1}, '
          f'coranks={sorted(coranks)}, max example={example}, weighted sum={total}, '
          f'own weight={sum(map(totient, own))}')
    if exhaustive:
        assert exact_bound % 2 == 0
        print(f'T={window}: first-layer upper bound {exact_bound // 2}'
              f' vs own row count {sum(map(totient, own)) * window}')
        if direct:
            corank = direct_even_corank(p, window, cutoff, chart, max_degree)
            assert corank == exact_bound // 2
            print(f'direct global even Newton evaluation independently matches corank {corank}')
    if weight_certificate:
        rational_weight_certificate(scales, low_index, rank)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bound', type=int)
    parser.add_argument('prime', type=int)
    parser.add_argument('--cutoff', type=int)
    parser.add_argument('--all', action='store_true')
    parser.add_argument('--unrestricted', action='store_true')
    parser.add_argument('--window-exponent', type=int, default=5)
    parser.add_argument('--direct', action='store_true')
    parser.add_argument('--weight-certificate', action='store_true')
    args = parser.parse_args()
    run(args.bound, args.prime, args.cutoff, args.all, args.unrestricted,
        args.window_exponent, args.direct, args.weight_certificate)
