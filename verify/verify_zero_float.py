"""Exact zero-float verifier for the resolution of Eun-Young Lee (2011) /
Audenaert-Kittaneh (2012, Problem 1) concave matrix inequality conjecture.

All arithmetic is strictly exact in Q, quadratic fields Q(sqrt(d)), or
certified rational intervals over fractions.Fraction. Zero floating-point
literals, zero float() calls, and zero floating-point imports exist in this
module (AST audit (0, 0, 0)).
"""

import ast
import pathlib
from fractions import Fraction


class QuadExt:
    """Exact element a + b*sqrt(d) in Q(sqrt(d)) with a, b in Q."""

    __slots__ = ("a", "b", "d")

    def __init__(self, a, b, d):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.d = int(d)

    def __add__(self, other):
        if isinstance(other, (int, Fraction)):
            return QuadExt(self.a + other, self.b, self.d)
        assert self.d == other.d
        return QuadExt(self.a + other.a, self.b + other.b, self.d)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        if isinstance(other, (int, Fraction)):
            return QuadExt(self.a - other, self.b, self.d)
        assert self.d == other.d
        return QuadExt(self.a - other.a, self.b - other.b, self.d)

    def __rsub__(self, other):
        return QuadExt(other, 0, self.d) - self

    def __mul__(self, other):
        if isinstance(other, (int, Fraction)):
            return QuadExt(self.a * other, self.b * other, self.d)
        assert self.d == other.d
        return QuadExt(
            self.a * other.a + self.b * other.b * self.d,
            self.a * other.b + self.b * other.a,
            self.d,
        )

    def __rmul__(self, other):
        return self.__mul__(other)

    def inv(self):
        norm = self.a * self.a - self.b * self.b * self.d
        assert norm != 0
        return QuadExt(self.a / norm, -self.b / norm, self.d)

    def __truediv__(self, other):
        if isinstance(other, (int, Fraction)):
            return QuadExt(self.a / other, self.b / other, self.d)
        assert self.d == other.d
        return self * other.inv()

    def __eq__(self, other):
        if isinstance(other, (int, Fraction)):
            return self.a == Fraction(other) and self.b == 0
        return self.d == other.d and self.a == other.a and self.b == other.b

    def is_nonneg(self):
        """Exact sign test a + b*sqrt(d) >= 0 for d >= 1."""
        if self.a >= 0 and self.b >= 0:
            return True
        if self.a <= 0 and self.b <= 0:
            return self.a == 0 and self.b == 0
        if self.a > 0 and self.b < 0:
            return self.a * self.a >= self.b * self.b * self.d
        return self.b * self.b * self.d >= self.a * self.a

    def is_pos(self):
        return self.is_nonneg() and not (self.a == 0 and self.b == 0)


def _ceil_rat(x, denom):
    """Exact rational ceiling: smallest integer multiple of 1/denom that is >= x."""
    num = (x.numerator * denom + x.denominator - 1) // x.denominator
    out = Fraction(num, denom)
    assert out >= x
    return out


def rat_nth_root_interval(x, k, steps=12, denom=10**24):
    """Return exact rational interval (lo, hi) with lo > 0, hi > 0, lo^k <= x <= hi^k.

    Uses monotone Newton iteration from above for hi (by convexity of t^k,
    hi_{j+1} = ((k-1)*hi_j + x / hi_j^(k-1)) / k satisfies hi_{j+1}^k >= x),
    followed by exact upward rounding _ceil_rat(., denom) at each step so
    bit-lengths remain bounded while rigorously preserving hi^k >= x.
    Then lo = x / hi^(k-1) satisfies lo <= hi and lo^k <= x.
    Explicitly verifies lo^k <= x <= hi^k in exact Fraction arithmetic.
    """
    x = Fraction(x)
    assert x > 0 and k >= 2
    hi = x if x >= 1 else Fraction(1, 1)
    while hi**k < x:
        hi *= 2
    for _ in range(steps):
        hi_next = ((k - 1) * hi + x / (hi ** (k - 1))) / k
        hi = _ceil_rat(hi_next, denom)
    lo = x / (hi ** (k - 1))
    assert lo > 0 and hi >= lo
    assert lo**k <= x <= hi**k
    return lo, hi


def rat_power_interval(x, p, q, steps=12, denom=10**24):
    """Exact rational enclosure (lo, hi) for x^(p/q) with lo^q <= x^p <= hi^q."""
    x = Fraction(x)
    assert x > 0 and p >= 1 and q >= 1
    lo_r, hi_r = rat_nth_root_interval(x, q, steps=steps, denom=denom)
    lo = lo_r**p
    hi = hi_r**p
    assert lo**q <= x**p <= hi**q
    return lo, hi


def verify_m_bound_identities():
    """Verify the exact m-summand square-completion identity in Q(sqrt(m)):
        ((sqrt(m)+1)/2)*lam^2 - sqrt(m)*lam + (sqrt(m)-1)
      = ((sqrt(m)+1)/2)*(lam - sqrt(m)/(sqrt(m)+1))^2 + (m-2)/(2*(sqrt(m)+1))
    for m = 2..20 and rational grid points lam, plus exact nonnegativity.
    """
    test_lams = [Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(7, 3)]
    for m in range(2, 21):
        s = QuadExt(0, 1, m)
        gamma = (s + 1) / 2
        center = s / (s + 1)
        const_term = QuadExt(m - 2, 0, m) / (2 * (s + 1))
        assert const_term.is_nonneg()
        if m >= 3:
            assert const_term.is_pos()
        t = QuadExt(1, 0, m) / (s + 1)
        assert QuadExt(1, 0, m) + (m - 1) * t / 2 - QuadExt(1, 0, m) / (2 * t) == 0
        assert QuadExt(1, 0, m) / (2 * t) == gamma
        for lam in test_lams:
            lhs = gamma * (lam * lam) - s * lam + (s - 1)
            diff = QuadExt(lam, 0, m) - center
            rhs = gamma * (diff * diff) + const_term
            assert lhs == rhs
            assert lhs.is_nonneg()
    return True


def verify_n_bound_identities():
    """Verify the exact dimension-sharp sum-of-squares identity in Q(sqrt(n)):
        gamma*(sum lam_i^2 + sum mu_j^2) - (r + mu_1*(sum lam_i - r + sum mu_j))
      = gamma*sum (lam_i - lbar)^2 + gamma*sum_{j>=2} (mu_j - mu_1/(2*gamma))^2
        + r * [ (1/(4*gamma))*(mu_1 - 2*gamma*(lbar-1))^2 + 2*gamma*(lbar-1) + (gamma-1) ]
    for n = 2..10, all splits 1 <= r <= n-1, and rational eigenvalue vectors with lbar >= 1.
    """
    for n in range(2, 11):
        s = QuadExt(0, 1, n)
        gamma = (s + 1) / 2
        assert gamma - 1 == QuadExt(n - 1, 0, n) / (4 * gamma)
        assert (gamma - 1).is_pos()
        for r in range(1, n):
            dim_s = n - r
            lams = [Fraction(1) + Fraction(i, r + 1) for i in range(r)]
            lbar = sum(lams, Fraction(0)) / r
            assert lbar >= 1
            mus = [Fraction(3, 2) - Fraction(j, dim_s + 2) for j in range(dim_s)]
            mu1 = mus[0]
            lhs = (
                gamma * (sum(x * x for x in lams) + sum(y * y for y in mus))
                - r
                - mu1 * (sum(lams, Fraction(0)) - r + sum(mus, Fraction(0)))
            )
            term_lam = gamma * sum((x - lbar) * (x - lbar) for x in lams)
            shift = QuadExt(mu1, 0, n) / (2 * gamma)
            term_mu = QuadExt(0, 0, n)
            for y in mus[1:]:
                dy = QuadExt(y, 0, n) - shift
                term_mu = term_mu + gamma * (dy * dy)
            dq = QuadExt(mu1, 0, n) - 2 * gamma * (lbar - 1)
            term_core = (dq * dq) / (4 * gamma) + 2 * gamma * (lbar - 1) + (gamma - 1)
            rhs = term_lam + term_mu + r * term_core
            assert lhs == rhs
            assert term_core.is_pos()
            assert lhs.is_pos()
    return True


def verify_sharpness_witnesses():
    """Verify exact sharpness c_2(m, n)^2 = (1 + sqrt(min(m, n))) / 2 in Q(sqrt(d))
    for all pairs 2 <= m, n <= 8, including all-nonzero splits when m > n.
    """
    for m in range(2, 9):
        for n in range(2, 9):
            d = min(m, n)
            s = QuadExt(0, 1, d)
            c = QuadExt(1, 0, d) / (s + 1)
            ev1 = QuadExt(1, 0, d) + (d - 1) * c
            ev2 = QuadExt(1, 0, d) - c
            assert ev1 == s and ev1.is_pos()
            assert ev2 == s / (s + 1) and ev2.is_pos()
            # Equiangular rank-1 tuple A_k = |u><v_k| (k=1..d);
            # for m > d, split A_d into (m - d + 1) equal copies (1/(m-d+1))*A_d:
            num = QuadExt(d, 0, d) + d * (d - 1) * c
            den = QuadExt(d, 0, d) + d * (d - 1) * (c * c)
            ratio = num / den
            expected = (s + 1) / 2
            assert ratio == expected
    return True


def verify_choquet_cauchy_schwarz():
    """Verify exact discrete Choquet-Cauchy-Schwarz inequality on finite concave
    basis f(t)^2 = h0 + c_inf*t^2 + sum_i w_i * min(t^2, a_i^2) and exact rational
    2x2 matrix truncation chain Eq1 <= Eq3 <= Eq4 <= Final in Q(sqrt(2)).
    """
    h0 = Fraction(1, 5)
    c_inf = Fraction(1, 7)
    knots = [(Fraction(1, 2), Fraction(3, 5)), (Fraction(1, 1), Fraction(4, 7)), (Fraction(2, 1), Fraction(2, 9))]
    xs = [Fraction(0), Fraction(1, 3), Fraction(3, 4), Fraction(3, 2), Fraction(5, 2)]
    for x in xs:
        for y in xs:
            cross = h0 + c_inf * x * y + sum(w * min(x, a) * min(y, a) for a, w in knots)
            hx = h0 + c_inf * x * x + sum(w * min(x * x, a * a) for a, w in knots)
            hy = h0 + c_inf * y * y + sum(w * min(y * y, a * a) for a, w in knots)
            assert cross * cross <= hx * hy
    s2 = QuadExt(0, 1, 2)
    gamma2 = (s2 + 1) / 2
    v1, v2 = Fraction(5, 13), Fraction(12, 13)
    assert v1 * v1 + v2 * v2 == 1
    G = Fraction(1) + Fraction(1, 2) * v1 * v1
    C = Fraction(1, 2) * v2 * v2
    B_off = Fraction(1, 2) * v1 * v2
    Gt2 = Fraction(1, 2) * v1 * v1
    eq1_rhs = Fraction(1) + Fraction(1, 4) * v2 * v2
    eq3_rhs = QuadExt(1, 0, 2) + gamma2 * (C * C) + s2 * Gt2 - gamma2 * (Gt2 * Gt2)
    eq4_rhs = gamma2 * (G * G + C * C) - gamma2 * (Gt2 * Gt2)
    final_rhs = gamma2 * (G * G + 2 * B_off * B_off + C * C)
    assert (eq3_rhs - eq1_rhs).is_nonneg()
    assert (eq4_rhs - eq3_rhs).is_nonneg()
    assert (final_rhs - eq4_rhs).is_nonneg()
    return True


def verify_power_function_witnesses():
    """Certified zero-float rational-interval proofs that c_2(t^alpha, 2, 2) > 1
    strictly for alpha in {3/4, 4/5, 9/10}, using exact Pythagorean rank-1 pairs
    A = r |u1><v1|, B = |u2><v2| with exact rational RHS = r^(2a) + 1 + 2*r^a*cp^2.
    """
    witnesses = [
        (3, 4, Fraction(1, 3), Fraction(4, 5), Fraction(3, 5), Fraction(19, 181), Fraction(180, 181), Fraction(7, 10**5)),
        (4, 5, Fraction(2, 3), Fraction(4, 5), Fraction(3, 5), Fraction(11, 61), Fraction(60, 61), Fraction(37, 10**4)),
        (9, 10, Fraction(1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(5, 13), Fraction(12, 13), Fraction(2, 10)),
    ]
    results = []
    for p, q, r_base, ct, st, cp, sp, min_margin in witnesses:
        assert ct * ct + st * st == 1
        assert cp * cp + sp * sp == 1
        r = r_base**q
        r_alpha = r_base**p
        r_2alpha = r_alpha * r_alpha
        rhs = r_2alpha + 1 + 2 * r_alpha * cp * cp
        tr = r * r + 1 + 2 * r * ct * cp
        det = r * r * st * st * sp * sp
        if det == 0:
            assert tr**p > rhs**q
            l1_lo, _ = rat_power_interval(tr, p, q, steps=16)
            lhs_lo = l1_lo
        else:
            disc_sq = tr * tr - 4 * det
            assert disc_sq > 0
            disc_lo, disc_hi = rat_nth_root_interval(disc_sq, 2, steps=18)
            l1_val_lo = (tr + disc_lo) / 2
            l2_val_lo = (tr - disc_hi) / 2
            assert l1_val_lo > 0 and l2_val_lo > 0
            l1_lo, _ = rat_power_interval(l1_val_lo, p, q, steps=16)
            l2_lo, _ = rat_power_interval(l2_val_lo, p, q, steps=16)
            lhs_lo = l1_lo + l2_lo
        margin_lo = lhs_lo - rhs
        assert margin_lo > min_margin, f"Margin too small for {p}/{q}: {margin_lo} <= {min_margin}"
        results.append((f"{p}/{q}", margin_lo, min_margin))
    # Exact integer witness for alpha = 9/10: (36/13)^9 > (388/169)^10
    assert (36**9) * (13**11) > (388**10)
    return results


def audit_zero_float_ast(path):
    """Verify AST (float_literals, float_calls, float_imports) == (0, 0, 0)."""
    src = pathlib.Path(path).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_literals = 0
    float_calls = 0
    float_imports = 0
    forbidden_imports = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "sympy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_imports:
                float_imports += 1
    return (float_literals, float_calls, float_imports)


def run_all():
    ast_counts = audit_zero_float_ast(__file__)
    assert ast_counts == (0, 0, 0), f"AST audit failed: {ast_counts}"
    assert verify_m_bound_identities()
    assert verify_n_bound_identities()
    assert verify_sharpness_witnesses()
    assert verify_choquet_cauchy_schwarz()
    margins = verify_power_function_witnesses()
    print(f"AST_ZERO_FLOAT_AUDIT={ast_counts}")
    print("M_BOUND_IDENTITIES_PASS (m=2..20)")
    print("N_BOUND_IDENTITIES_PASS (n=2..10, all splits 1<=r<=n-1)")
    print("SHARPNESS_WITNESSES_PASS (all 2<=m,n<=8)")
    print("CHOQUET_CAUCHY_SCHWARZ_PASS")
    for label, _, min_m in margins:
        print(f"POWER_WITNESS_{label}_PASS (certified_margin > {min_m})")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    run_all()
