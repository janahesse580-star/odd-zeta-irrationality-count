"""Exact odd-zeta counting certificate with eleven cap primes."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
DEEPER = run_path(str(HERE / "odd-zeta-count-deeper-core-check.py"))
EULER = DEEPER["EULER"]
CAP_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def certify():
    DEEPER["configure"]()
    EULER["check_small_distribution"]()
    EULER["LOW"]["private_envelope"] = EULER["private_envelope"]
    DEEPER["SOURCE"]["CHECKER"]["certify"](
        F("0.4361"), F("0.346092"), F("1.72552988"), F("1.72553008"),
        primes=CAP_PRIMES, refinement_floor=F(1, 10), half_slope_support=True,
    )


if __name__ == "__main__":
    certify()
