"""Direct exact validation of the complete-block change modulo p^P."""

from math import comb


def binomial(x, j):
    return (-1) ** j * comb(j - x - 1, j) if x < 0 else comb(x, j)


def difference(r, window, i, m):
    return sum((-1) ** (i - z) * comb(i, z) * comb(r + window * z, m)
               for z in range(i + 1))


def solve_modular(matrix, rhs, p, modulus):
    system = [[*(x % modulus for x in row), y % modulus] for row, y in zip(matrix, rhs)]
    n = len(system)
    for j in range(n):
        pivot = next(i for i in range(j, n) if system[i][j] % p)
        system[j], system[pivot] = system[pivot], system[j]
        unit = pow(system[j][j], -1, modulus)
        system[j] = [x * unit % modulus for x in system[j]]
        for i, row in enumerate(system):
            if i != j and row[j]:
                factor = row[j]
                system[i] = [(x - factor * y) % modulus for x, y in zip(row, system[j])]
    return [row[-1] for row in system]


def check(p, exponent, precision, local_cutoff):
    window = p ** exponent
    modulus = p ** precision
    block_count = local_cutoff + precision - 1
    coefficients = []
    checked = 0
    for i in range(block_count):
        block_rows = []
        rhs = []
        for r in range(window):
            base = (r + 1) * (i + 2) if i < local_cutoff else 0
            for j, existing in enumerate(coefficients):
                for ell, value in enumerate(existing):
                    entry = difference(r, window, i, j * window + ell)
                    assert entry % p ** (i - j) == 0
                    base -= entry * value
                    checked += 1
            row = [difference(r, window, i, i * window + ell) for ell in range(window)]
            assert [x % p for x in row] == [comb(r, ell) % p for ell in range(window)]
            for ell in range(window):
                assert difference(r, window, i, (i + 1) * window + ell) == 0
                checked += 1
            block_rows.append(row)
            rhs.append(base)
        result = solve_modular(block_rows, rhs, p, modulus)
        if i >= local_cutoff:
            assert all(x % p ** (i - local_cutoff + 1) == 0 for x in result)
        coefficients.append(result)
    for r in range(window):
        for z in range(-7, 8):
            x = r + window * z
            actual = sum(value * binomial(x, j * window + ell)
                         for j, block in enumerate(coefficients) for ell, value in enumerate(block))
            target = sum((r + 1) * (i + 2) * binomial(z, i) for i in range(local_cutoff))
            assert (actual - target) % modulus == 0
    print(f'p={p}, T={window}, P={precision}, local cutoff={local_cutoff}, '
          f'checked entries={checked}, signed sample values={15 * window}')


if __name__ == '__main__':
    for parameters in ((3, 1, 4, 3), (3, 2, 3, 3), (5, 1, 3, 4),
                       (5, 2, 2, 3), (7, 1, 4, 2)):
        check(*parameters)
