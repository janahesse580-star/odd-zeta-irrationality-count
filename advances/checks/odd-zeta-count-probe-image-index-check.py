"""Check the combined Chebyshev and prime-layer image-index budget."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


def certify():
    chebyshev = run_path(str(Path(__file__).with_name("odd-zeta-count-chebyshev-probe-check.py")))
    all_orbits = chebyshev["ALL_ORBITS"]
    multipliers = chebyshev["MULTIPLIERS"]
    (omega_low, omega_high), (psi_low, _) = chebyshev["BASE"]["euler_intervals"]()
    count, private, shared, square = multipliers["moment_shapes"]()
    union_low = omega_low * (private + shared)
    union_high = omega_high * (private + shared)
    square_low = psi_low * (square + all_orbits["extra_square_shape"]())
    shared_high = omega_high * shared

    alpha = F(29, 50)
    tau, ellipse, surplus, scale = F(5000), F(87, 50), F(15471, 5000), F(7983, 4000)
    prime_floor = F(1, 100)
    nullity = (1 - alpha) * count
    fraction = shared_high / union_low
    rank_margin = union_low - nullity
    assert 0 < fraction < 1 and rank_margin > shared_high
    assert rank_margin > (1 - multipliers["CUT"])**2 * fraction / (8 * (1 - fraction)**2)

    shape = 1 + 2 * tau
    probe_low, probe_high = (shape * surplus * z / 2 for z in (union_low, union_high))
    radius = (ellipse + 1 / ellipse) / 2
    virtual = (tau + F(1, 2)) / radius - F(1, 2)
    assert 1 < probe_low <= probe_high < virtual < tau

    log_bounds = chebyshev["log_bounds"]
    integral = chebyshev["integrated_cost_upper"](virtual, probe_high)
    integral += 2 * tau * (probe_high - probe_low)
    assert integral < 0
    probe_cost = integral / probe_high - probe_low * log_bounds(ellipse)[0]
    image_index = probe_low / 4 + (1 - prime_floor) / 2
    image_index -= (1 - prime_floor**2) / (16 * probe_low)
    decay = (1 + tau) * log_bounds(1 + tau)[0] - tau * log_bounds(tau)[1]
    height = shape / (3 * surplus) * (union_high / nullity - square_low / union_high) * scale**3
    margin = decay - 1 - probe_cost + image_index - height
    coefficient = alpha * count * scale
    assert height > 0 and height < F(430703323, 100000)
    assert image_index > F(108046627, 100000) and margin > F(61904, 100000)
    assert coefficient == F(604169142561, 857500000000)
    print(f"Probe interval [{float(probe_low):.12f}, {float(probe_high):.12f}].")
    print(f"Virtual cutoff {float(virtual):.12f}; probe cost < {float(probe_cost):.12f}.")
    print(f"Image index > {float(image_index):.12f}; height < {float(height):.12f}.")
    print(f"Exponent margin > {float(margin):.12f}.")
    print(f"Coefficient = {coefficient} = {float(coefficient):.15f}.")


if __name__ == "__main__":
    certify()
