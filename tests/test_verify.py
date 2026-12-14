"""Pytest suite with adversarial negative controls for the resolution of
Eun-Young Lee (2011) / Audenaert-Kittaneh (2012, Problem 1) conjecture.
"""

from fractions import Fraction
import pathlib
import sys

import mpmath as mp
import pytest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf
import hp_check as hpc


def test_zero_float_ast_is_strictly_000():
    counts = vzf.audit_zero_float_ast(ROOT / "verify" / "verify_zero_float.py")
    assert counts == (0, 0, 0)


def test_exact_m_and_n_bound_identities():
    assert vzf.verify_m_bound_identities()
    assert vzf.verify_n_bound_identities()


def test_exact_sharpness_and_choquet():
    assert vzf.verify_sharpness_witnesses()
    assert vzf.verify_choquet_cauchy_schwarz()


def test_certified_power_function_witnesses():
    res = vzf.verify_power_function_witnesses()
    assert len(res) == 3
    for _, margin_lo, min_m in res:
        assert margin_lo > min_m


def test_hp_checks_50_digits():
    hpc.check_sharpness_and_unattained_concave()
    hpc.check_power_function_witnesses_hp()
    hpc.check_general_nonnormal_matrices_hp()


# --- Adversarial Negative Controls ---


def test_negative_control_nonconcave_square_violates_bound():
    """Adversarial control: dropping concavity (f(t) = t^2, convex) violates
    the sqrt((1 + sqrt(2))/2) bound even for scalar 1x1 matrices A = B = 1!
    || (1 + 1)^2 ||_2 = 4 > sqrt((1+sqrt(2))/2) * (1^2 + 1^2) = 2 * sqrt((1+sqrt(2))/2).
    In exact Q(sqrt(2)): 16 > 4 * ((1 + sqrt(2))/2) = 2 + 2*sqrt(2).
    """
    s2 = vzf.QuadExt(0, 1, 2)
    lhs_sq = vzf.QuadExt(16, 0, 2)
    rhs_sq = 4 * ((s2 + 1) / 2)
    assert (lhs_sq - rhs_sq).is_pos()


def test_negative_control_suboptimal_constant_fails_for_every_mn():
    """Adversarial control: any constant c < sqrt((1 + sqrt(min(m, n))) / 2)
    is strictly violated by the equiangular rank-1 witness for every 2 <= m, n <= 6.
    """
    for m in range(2, 7):
        for n in range(2, 7):
            d = min(m, n)
            s = vzf.QuadExt(0, 1, d)
            c = vzf.QuadExt(1, 0, d) / (s + 1)
            ratio_sq = (vzf.QuadExt(d, 0, d) + d * (d - 1) * c) / (
                vzf.QuadExt(d, 0, d) + d * (d - 1) * (c * c)
            )
            suboptimal_sq = (s + 1) / 2 - Fraction(1, 1000000)
            assert (ratio_sq - suboptimal_sq).is_pos()


def test_negative_control_unit_constant_fails_for_power_above_two_thirds():
    """Adversarial control: c = 1 fails strictly for f(t) = t^alpha in Frobenius norm
    at alpha = 3/4, 4/5, 9/10 (whereas c = 1 holds for alpha <= 1/2).
    """
    res = vzf.verify_power_function_witnesses()
    assert all(margin_lo > 0 for _, margin_lo, _ in res)


def test_negative_control_strict_inequality_for_kink_with_r_positive():
    """Adversarial control: for f_1(t) = min(t, 1) when r = dim(W) >= 1,
    strict inequality holds (equality is impossible by Theorem 2).
    """
    mp.mp.dps = 50
    A = mp.matrix([[mp.mpf(2), mp.mpf(0)], [mp.mpf(0), mp.mpf(0)]])
    B = mp.matrix([[mp.mpf("0.5"), mp.mpf("0.5")], [mp.mpf("0.5"), mp.mpf("0.5")]])
    f1 = lambda t: t if t < 1 else mp.mpf(1)
    lhs = hpc.frob_sq(hpc.mat_abs_f(A + B, f1))
    rhs = hpc.frob_sq(hpc.mat_abs_f(A, f1) + hpc.mat_abs_f(B, f1))
    bound = (1 + mp.sqrt(2)) / 2
    assert lhs < bound * rhs - mp.mpf("0.1")


def test_negative_control_ast_detector_catches_float():
    """Adversarial control: verify audit_zero_float_ast flags a file containing a float."""
    tmp = ROOT / "tests" / "_tmp_float_probe.py"
    try:
        tmp.write_text("import math\nx = float(1.5)\n", encoding="utf-8")
        counts = vzf.audit_zero_float_ast(tmp)
        assert counts == (1, 1, 1)
    finally:
        if tmp.exists():
            tmp.unlink()
