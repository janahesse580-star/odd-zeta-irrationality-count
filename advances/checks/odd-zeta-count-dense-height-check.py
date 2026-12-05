"""Certify the combined dense-family parameters and reused row-minor divisors."""

from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path


directory = Path(__file__).resolve().parent
entropy_interval = run_path(str(directory / 'odd-zeta-count-finite-check.py'))['entropy_interval']
log_interval = run_path(str(directory / 'odd-zeta-count-finite-check.py'))['log_interval']
gcd_checks = run_path(str(directory / 'odd-zeta-count-dense-height-gcd-check.py'))


def confirm_parameters():
    is_prime = gcd_checks['is_prime']
    tail = sum(Q(1, p*p) for p in range(7, 2001) if is_prime(p)) + Q(1, 2000)
    assert tail < Q(13, 250)
    assert 1 - Q(13, 250)/Q(39, 200) == Q(11, 15)
    density = Q(21, 25)*Q(49, 100)*Q(4, 15)*Q(11, 15)
    rho = Q(2, 25)
    assert density > rho

    # The rounded endpoints of the Lean prime estimate are >= 10^10.
    assert 3*10**11//20 - 1 >= 10**10
    assert log_interval(Q(10**10))[0] > 22
    assert log_interval(Q(10**11))[1] < 26
    assert 300_000**2 < 10**11
    assert Q(17, 20) - Q(1, 10**11) - Q(23, 20)/(210*22) - Q(26, 300_000) > Q(849, 1000)

    alpha = Q(3, 4)
    gamma = Q(4, 5)
    upper_mean = Q(29, 50)
    lower_mean = Q(57, 100)
    assert gamma*lower_mean/(1-alpha) > 1+(1-gamma)*alpha/(1-alpha)
    assert gamma*lower_mean > 1-gamma

    shape = Q(9, 2)
    eta_factor = Q(11, 10)
    beta = Q(13, 25)
    moment_degree = shape*eta_factor*upper_mean*rho
    assert moment_degree == Q(2871, 12500) < Q(231, 1000)
    height_rate = shape/2*upper_mean/(1-alpha)*(1-gamma**2*(1-alpha))
    assert height_rate == Q(5481, 1250)
    height = height_rate/eta_factor * beta**3 * Q(2, 3)
    assert height < Q(187, 500)
    decay = entropy_interval(Q(7, 4))[0]
    assert decay > Q(9, 5)
    assert (1-Q(231, 1000))*Q(9, 5)-1-Q(187, 500) == Q(51, 5000) > 0
    assert alpha * rho * beta == Q(39, 1250)
    density_weighted = Q(849, 1000)*Q(4, 15)*Q(11, 15)*log_interval(Q(100, 51))[0]
    rho, alpha = Q(111, 1000), Q(71, 100)
    mean_low, mean_high = Q(574, 1000), Q(576, 1000)
    eta_factor, beta = Q(775, 1000), Q(503, 1000)
    assert density_weighted > rho
    assert gamma*mean_low/(1-alpha) > max(1+(1-gamma)*alpha/(1-alpha), (1-gamma)/(1-alpha))
    assert shape*eta_factor*mean_high*rho == Q(278721, 1250000) < Q(2231, 10000)
    height_weighted = shape/2*mean_high*(1/(1-alpha)-gamma**2)*Q(2, 3)*beta**3/eta_factor
    assert height_weighted == Q(1748982651561, 4389648437500) < Q(3986, 10000)
    assert decay > Q(901, 500)
    assert (1-Q(2231, 10000))*Q(901, 500) - 1 - Q(3986, 10000) == Q(6869, 5_000_000) > 0
    assert alpha*rho*beta == Q(3964143, 100_000_000)
    print('Certified both parameter sets and Lean interval corollary; final constant 3964143/100000000.')


if __name__ == '__main__':
    confirm_parameters()
    total, nonzero = gcd_checks['check_divisors']()
    print(f'Checked {total} exact simultaneous row-minor divisibility cases ({nonzero} nonzero).')
