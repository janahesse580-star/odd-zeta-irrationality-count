"""Exact complete-group certificate with a lower core cutoff."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
EULER = run_path(str(HERE / "odd-zeta-count-euler-tail-check.py"))
SOURCE = EULER["SOURCE"]


def configure():
    SOURCE["nonlinear_rows"].__globals__["CORE_FLOOR"] = F(1, 100)
    SOURCE["discount_hinges"].cache_clear()
    EULER["costs_at_prices"].cache_clear()


def certify():
    configure()
    EULER["check_small_distribution"]()
    EULER["LOW"]["private_envelope"] = EULER["private_envelope"]
    SOURCE["CHECKER"]["certify"](
        F("0.43668"), F("0.341445"), F("1.72546632"), F("1.72546651"),
        primes=SOURCE["PRIMES"], refinement_floor=F(1, 10), half_slope_support=True,
    )


if __name__ == "__main__":
    certify()
