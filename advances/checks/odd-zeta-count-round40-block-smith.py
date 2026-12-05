"""Blocked exact Smith layers for the p=5 balanced five-scale example."""

from fractions import Fraction
from pathlib import Path
from runpy import run_path
from sys import argv
from time import perf_counter

import numpy as np


P = 5
ROOT = Path(__file__).resolve().parent
JORDAN = run_path(str(ROOT / "odd-zeta-count-round37-own-rank-defect-check.py"))["jordan"]


def direction_rows(modulus):
    a3, a5 = JORDAN(2, 3), JORDAN(2, 5)
    b3, b5 = JORDAN(6, 3), JORDAN(6, 5)
    det = a3 * b5 - a5 * b3
    assert det % P
    directions = {2: [], 3: [Fraction(0), Fraction(0), Fraction(1)], 6: []}
    for d in (5, 10, 3):
        c3, c5 = JORDAN(d, 3), JORDAN(d, 5)
        directions[2].append(Fraction(-c3 * b5 + c5 * b3, det))
        directions[6].append(Fraction(-a3 * c5 + a5 * c3, det))
    arrays = np.zeros((7, 3), dtype=np.int64)
    for d, row in directions.items():
        arrays[d] = [v.numerator * pow(v.denominator, -1, modulus) % modulus for v in row]
    assert np.array_equal(arrays[[2, 3, 6]] % P, [[0, 1, 1], [0, 0, 1], [3, 0, 1]])
    return arrays


def factorial_tables(horizon, modulus):
    valuations = np.zeros(horizon + 1, dtype=np.int32)
    units = np.ones(horizon + 1, dtype=np.int64)
    inverse = units.copy()
    for n in range(1, horizon + 1):
        v, u = 0, n
        while u % P == 0:
            v += 1
            u //= P
        valuations[n] = valuations[n - 1] + v
        units[n] = units[n - 1] * u % modulus
        inverse[n] = pow(int(units[n]), -1, modulus)
    return valuations, units, inverse


def evaluation_matrix(window, degree, precision):
    modulus = P ** precision
    values = np.arange(1, 6 * window, dtype=np.int64)
    values = values[values % 6 != 0]
    denominators = 6 // np.gcd(values, 6)
    cutoffs = (degree - 4 * window, degree - 4 * window, degree)
    offsets = np.cumsum([0, *(d + 1 for d in cutoffs)])
    result = np.empty((values.size, offsets[-1]), dtype=np.int32)
    direction = direction_rows(modulus)[denominators]
    powers = np.array([P ** v for v in range(precision)] + [0], dtype=np.int64)
    valuations, units, inverse = factorial_tables(6 * window + 2 * degree, modulus)
    n = 2 * np.arange(degree + 1)

    def binomial(top):
        below = top - n
        nonnegative = np.maximum(below, 0)
        order = valuations[top] - valuations[n] - valuations[nonnegative]
        order = np.clip(order, 0, precision)
        coefficient = (units[top] * inverse[n] % modulus) * inverse[nonnegative] % modulus
        answer = coefficient * powers[order] % modulus
        return np.where(below >= 0, answer, 0)

    for start in range(0, values.size, 64):
        stop = min(start + 64, values.size)
        j = values[start:stop, None]
        even = (binomial(j) + binomial(j + n - 1)) % modulus
        even[:, 0] = 1
        for c, h in enumerate(cutoffs):
            result[start:stop, offsets[c]:offsets[c + 1]] = (
                direction[start:stop, c, None] * even[:, :h + 1] % modulus
            )
    return result


def pivot_block(matrix, offset, panel_width):
    """Choose an invertible p-unit submatrix using residue-field pivots."""
    rows, columns = matrix.shape
    for left in range(offset, columns, panel_width):
        panel = (matrix[offset:, left:left + panel_width] % P).astype(np.int16)
        row_ids = np.arange(offset, rows)
        pivot_columns = []
        used = 0
        for c in range(panel.shape[1]):
            active = np.flatnonzero(panel[used:, c])
            if not active.size:
                continue
            pick = used + int(active[0])
            if pick != used:
                panel[[used, pick]] = panel[[pick, used]]
                row_ids[[used, pick]] = row_ids[[pick, used]]
            inverse = pow(int(panel[used, c]), -1, P)
            factors = panel[used + 1:, c] * inverse % P
            panel[used + 1:, c:] = (panel[used + 1:, c:] - factors[:, None] * panel[used, c:]) % P
            pivot_columns.append(left + c)
            used += 1
            if used == rows - offset:
                break
        if used:
            return row_ids[:used], pivot_columns
    return (), ()


def move_front(matrix, offset, indices, axis):
    at, position = {}, {}
    for target, original in enumerate(indices, offset):
        pick = position.get(original, original)
        if pick == target:
            continue
        displaced = at.get(target, target)
        if axis == 0:
            matrix[[target, pick]] = matrix[[pick, target]]
        else:
            matrix[:, [target, pick]] = matrix[:, [pick, target]]
        at[target], at[pick] = original, displaced
        position[original], position[displaced] = target, pick


def modular_inverse(block, modulus):
    size = block.shape[0]
    augmented = np.concatenate([block, np.eye(size, dtype=np.int64)], axis=1)
    for j in range(size):
        choices = np.flatnonzero(augmented[j:, j] % P)
        assert len(choices)
        pick = j + int(choices[0])
        if pick != j:
            augmented[[j, pick]] = augmented[[pick, j]]
        unit = pow(int(augmented[j, j]), -1, modulus)
        augmented[j] = augmented[j] * unit % modulus
        factors = augmented[:, j].copy()
        factors[j] = 0
        augmented = (augmented - factors[:, None] * augmented[j]) % modulus
    return augmented[:, size:]


def subtract_schur(matrix, first, count, modulus):
    end = first + count
    if end >= min(matrix.shape):
        return
    assert count * (modulus - 1) ** 2 < 2 ** 53
    inverse = modular_inverse(matrix[first:end, first:end], modulus).astype(np.float64)
    left = matrix[end:, first:end].astype(np.float64)
    # All partial sums are nonnegative integer sums below 2**53.
    coefficients = ((left @ inverse).astype(np.int64) % modulus).astype(np.float64)
    top = matrix[first:end, end:].astype(np.float64)
    for start in range(end, matrix.shape[0], 384):
        stop = min(start + 384, matrix.shape[0])
        product = (coefficients[start - end:stop - end] @ top).astype(np.int64)
        matrix[start:stop, end:] = (matrix[start:stop, end:] - product) % modulus


def smith_layers(matrix, precision, panel_width=160):
    modulus = P ** precision
    layers = []
    for depth in range(precision):
        first = 0
        report_at = 1500
        while first < min(matrix.shape):
            row_indices, column_indices = pivot_block(matrix, first, panel_width)
            count = len(column_indices)
            if not count:
                break
            move_front(matrix, first, row_indices, axis=0)
            move_front(matrix, first, column_indices, axis=1)
            subtract_schur(matrix, first, count, modulus)
            first += count
            if matrix.shape[0] >= 10000 and first >= report_at:
                print(f"layer {depth + 1}: {first} unit pivots", flush=True)
                report_at += 1500
        remaining = matrix.shape[0] - first
        print(f"layer {depth + 1}: {remaining} remaining after unit pivots", flush=True)
        if remaining == 0:
            break
        layers.append(remaining)
        residual = matrix[first:, first:]
        assert not np.any(residual % P)
        matrix = residual // P
        modulus //= P
    return layers


if __name__ == "__main__":
    expected = {25: [4, 3], 125: [20, 10], 625: [104, 95, 11, 3]}
    for window in map(int, argv[1:] or ("25", "125", "625")):
        k = 0
        while P ** k < window:
            k += 1
        assert window == P ** k and k >= 2
        precision = min(k + 3, 6)
        degree = 109 if window == 25 else (13 * (window + 2) + 2) // 3
        start = perf_counter()
        matrix = evaluation_matrix(window, degree, precision)
        print(f"T={window}, D={degree}, matrix {matrix.shape} at cap {precision}", flush=True)
        result = smith_layers(matrix, precision)
        if window in expected:
            assert result == expected[window]
        if k >= 4:
            assert result[0] == (window - (1 if k % 2 == 0 else 5)) // 6
            assert result[0] - result[1] == (9 if k % 2 == 0 else 10)
        print(f"T={window}: {result}, saturation={len(result) < precision}, "
              f"{perf_counter() - start:.2f}s", flush=True)
        del matrix
