"""Exact odd-zeta counting certificate with a larger Euler conditioning set."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
CHECKS = HERE
DEEPER = run_path(str(CHECKS / "odd-zeta-count-deeper-core-check.py"))
EULER = DEEPER["EULER"]
SOURCE = DEEPER["SOURCE"]
LOW = SOURCE["LOW"]
RANK = SOURCE["CHECKER"]

CAP_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
PARAMETERS = ("0.4361", "0.3464575", "1.72553223", "1.72553243")


def namespace(function):
    return getattr(function, "__wrapped__", function).__globals__


def configure(primes):
    DEEPER["configure"]()
    moments = EULER["PREVIOUS"]["upper_and_lower_moments"]
    for entry in (EULER["curves"], moments, SOURCE["nonlinear_rows"], RANK["rank_certificate"]):
        namespace(entry)["TRIM"] = primes
    for entry in (LOW["geometry"], LOW["OVERLAP"]["tail_zero_envelope"]):
        namespace(entry)["WEIGHTED"]["TRIM_PRIMES"] = primes
    namespace(LOW["geometry"])["TRIM_PRIMES"] = primes
    moments.cache_clear()
    EULER["check_small_distribution"]()
    LOW["private_envelope"] = EULER["private_envelope"]


def certify():
    configure(CAP_PRIMES)
    RANK["certify"](*map(F, PARAMETERS), primes=CAP_PRIMES,
                    refinement_floor=F(1, 10), half_slope_support=True)


if __name__ == "__main__":
    certify()
