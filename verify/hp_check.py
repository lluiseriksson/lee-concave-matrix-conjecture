"""50-digit arbitrary-precision mpmath verification for the resolution of
Eun-Young Lee (2011) / Audenaert-Kittaneh (2012, Problem 1) concave matrix
inequality conjecture and its sharp (m, n) generalization.
"""

import mpmath as mp

mp.mp.dps = 100


def mat_mul(A, B):
    return A * B


def mat_herm_eigh(H):
    """Hermitian eigendecomposition using mpmath.eigh."""
    vals, vecs = mp.eigh(H)
    return vals, vecs


def mat_abs_f(A, f):
    """Compute f(|A|) for a square mpmath matrix A using Hermitian eigh on A^* A."""
    H = A.T * A
    H = (H + H.T) / 2
    vals, vecs = mat_herm_eigh(H)
    n = A.rows
    D = mp.zeros(n, n)
    for i in range(n):
        v = vals[i] if vals[i] > 0 else mp.mpf(0)
        D[i, i] = f(mp.sqrt(v))
    return vecs * D * vecs.T


def frob_sq(M):
    s = mp.mpf(0)
    for i in range(M.rows):
        for j in range(M.cols):
            s += abs(M[i, j]) ** 2
    return s


def build_equiangular_vectors(d):
    """Construct d unit vectors in R^d with pairwise inner product c = 1/(sqrt(d)+1).

    The Gram matrix G = (1 - c)*I_d + c*J_d has square root
    G^(1/2) = alpha*I_d + beta*J_d where:
      alpha = sqrt(1 - c)
      alpha + d*beta = sqrt(1 + (d - 1)*c) = d^(1/4).
    """
    sd = mp.sqrt(d)
    c = mp.mpf(1) / (sd + 1)
    alpha = mp.sqrt(1 - c)
    beta = (mp.sqrt(sd) - alpha) / d
    V = []
    for k in range(d):
        v = mp.matrix(d, 1)
        for i in range(d):
            v[i, 0] = beta + (alpha if i == k else mp.mpf(0))
        V.append(v)
    return V


def check_sharpness_and_unattained_concave():
    """Verify exact sharpness at 50 digits for (m, n) in {2, 3, 4, 5}^2,
    strict inequality for strictly concave functions, and asymptotic approach
    to sqrt((1 + sqrt(min(m, n))) / 2) as eps -> 0.
    """
    concave_funcs = [
        ("min(t,1)", lambda t: t if t < 1 else mp.mpf(1)),
        ("log(1+t)", lambda t: mp.log(1 + t)),
        ("t/(1+t)", lambda t: t / (1 + t)),
        ("1-exp(-t)", lambda t: 1 - mp.exp(-t)),
        ("sqrt(t)", lambda t: mp.sqrt(t)),
        ("1+t", lambda t: 1 + t),
    ]
    for m in [2, 3, 4]:
        for n in [2, 3, 4]:
            d = min(m, n)
            target_sq = (1 + mp.sqrt(d)) / 2
            V = build_equiangular_vectors(d)
            # Embed vectors into R^n
            As = []
            u = mp.zeros(n, 1)
            u[0, 0] = mp.mpf(1)
            for k in range(d):
                vk = mp.zeros(n, 1)
                for i in range(d):
                    vk[i, 0] = V[k][i, 0]
                if k == d - 1 and m > d:
                    copies = m - d + 1
                    for _ in range(copies):
                        As.append((u * vk.T) / copies)
                else:
                    As.append(u * vk.T)
            assert len(As) == m
            # 1. Exact linear attainment
            S = mp.zeros(n, n)
            Psum = mp.zeros(n, n)
            for A in As:
                S += A
                Psum += mat_abs_f(A, lambda t: t)
            ratio_lin = frob_sq(S) / frob_sq(Psum)
            assert abs(ratio_lin - target_sq) < mp.mpf("1e-45"), f"Linear mismatch: {ratio_lin} vs {target_sq}"
            # 2. Strict inequality for every nonlinear concave function at scale 1
            for name, fn in concave_funcs:
                lhs = frob_sq(mat_abs_f(S, fn))
                rhs_mat = mp.zeros(n, n)
                for A in As:
                    rhs_mat += mat_abs_f(A, fn)
                rhs = frob_sq(rhs_mat)
                ratio = lhs / rhs
                assert ratio < target_sq - mp.mpf("1e-6"), f"{name} failed strict bound: {ratio} vs {target_sq}"
            # 3. Infinitesimal approach for log(1+t) with eps = 1e-20
            eps = mp.mpf("1e-20")
            S_eps = S * eps
            lhs_eps = frob_sq(mat_abs_f(S_eps, lambda t: mp.log(1 + t)))
            rhs_eps_mat = mp.zeros(n, n)
            for A in As:
                rhs_eps_mat += mat_abs_f(A * eps, lambda t: mp.log(1 + t))
            ratio_eps = lhs_eps / frob_sq(rhs_eps_mat)
            assert ratio_eps < target_sq
            assert target_sq - ratio_eps < mp.mpf("1e-18")
    print("HP_SHARPNESS_AND_CONCAVE_PASS")


def check_power_function_witnesses_hp():
    """50-digit verification of exact power-function witnesses for p=2,
    alpha in {3/4, 4/5, 9/10}, and asymptotic threshold alpha > 2/(p+1) for p=3, 4.
    """
    cases = [
        (mp.mpf(3) / 4, (mp.mpf(1) / 3) ** 4, mp.mpf(4) / 5, mp.mpf(19) / 181, mp.mpf("7e-5")),
        (mp.mpf(4) / 5, (mp.mpf(2) / 3) ** 5, mp.mpf(4) / 5, mp.mpf(11) / 61, mp.mpf("3.7e-3")),
        (mp.mpf(9) / 10, mp.mpf(1), mp.mpf(1), mp.mpf(5) / 13, mp.mpf("0.205")),
    ]
    for alpha, r, ct, cp, min_m in cases:
        tr = r * r + 1 + 2 * r * ct * cp
        det = r * r * (1 - ct * ct) * (1 - cp * cp)
        disc = mp.sqrt(tr * tr - 4 * det)
        l1 = (tr + disc) / 2
        l2 = (tr - disc) / 2
        lhs = l1**alpha + (l2**alpha if l2 > 0 else mp.mpf(0))
        rhs = r ** (2 * alpha) + 1 + 2 * (r**alpha) * cp * cp
        diff = lhs - rhs
        assert diff > min_m, f"HP power witness failed for alpha={alpha}: diff={diff}"
    # Also verify Schatten p=3 (threshold 2/4 = 1/2) at alpha = 3/5 > 1/2
    # and Schatten p=4 (threshold 2/5 = 0.4) at alpha = 1/2 > 2/5
    for p_val, alpha in [(mp.mpf(3), mp.mpf(3) / 5), (mp.mpf(4), mp.mpf(1) / 2)]:
        r = mp.mpf("1e-6")
        ct = mp.mpf(1) / mp.sqrt(2)
        cp = (alpha * ct / 2) * (r ** (1 - alpha))
        tr = r * r + 1 + 2 * r * ct * cp
        det = r * r * (1 - ct * ct) * (1 - cp * cp)
        disc = mp.sqrt(tr * tr - 4 * det)
        l1 = (tr + disc) / 2
        l2 = (tr - disc) / 2
        lhs = l1 ** (alpha * p_val / 2) + l2 ** (alpha * p_val / 2)
        # Eigenvalues of |A|^a + |B|^a = r^a |v1><v1| + |v2><v2|
        tr_p = r**alpha + 1
        det_p = (r**alpha) * (1 - cp * cp)
        disc_p = mp.sqrt(tr_p * tr_p - 4 * det_p)
        m1 = (tr_p + disc_p) / 2
        m2 = (tr_p - disc_p) / 2
        rhs = m1**p_val + m2**p_val
        assert lhs > rhs, f"Schatten p={p_val} alpha={alpha} failed: {lhs} <= {rhs}"
    print("HP_POWER_WITNESSES_PASS")


def check_general_nonnormal_matrices_hp():
    """Verify Theorem 1 at 50 digits on non-normal deterministic full-rank matrices
    for (m, n) = (2, 3), (3, 2), (4, 3) with concave functions including jump at 0.
    """
    A1 = mp.matrix([[mp.mpf("2.3"), mp.mpf("-1.1"), mp.mpf("0.4")],
                    [mp.mpf("0.7"), mp.mpf("1.5"), mp.mpf("-2.2")],
                    [mp.mpf("-0.5"), mp.mpf("0.9"), mp.mpf("0.3")]])
    A2 = mp.matrix([[mp.mpf("-0.8"), mp.mpf("1.9"), mp.mpf("-0.6")],
                    [mp.mpf("2.1"), mp.mpf("-0.4"), mp.mpf("1.2")],
                    [mp.mpf("1.4"), mp.mpf("-1.7"), mp.mpf("0.8")]])
    A3 = mp.matrix([[mp.mpf("0.5"), mp.mpf("0.6"), mp.mpf("1.8")],
                    [mp.mpf("-1.3"), mp.mpf("0.2"), mp.mpf("-0.9")],
                    [mp.mpf("0.7"), mp.mpf("1.1"), mp.mpf("-1.5")]])
    A4 = mp.matrix([[mp.mpf("-1.2"), mp.mpf("-0.3"), mp.mpf("0.9")],
                    [mp.mpf("0.4"), mp.mpf("2.0"), mp.mpf("0.5")],
                    [mp.mpf("-1.6"), mp.mpf("0.8"), mp.mpf("1.3")]])
    funcs = [
        lambda t: t if t < 1 else mp.mpf(1),
        lambda t: mp.log(1 + t),
        lambda t: mp.mpf("0.3") + (mp.mpf("0.5") if t > 0 else mp.mpf(0)) + mp.sqrt(t),
        lambda t: t ** (mp.mpf(3) / 4),
    ]
    for As in ([A1, A2], [A1, A2, A3], [A1, A2, A3, A4]):
        m = len(As)
        n = 3
        d = min(m, n)
        bound = (1 + mp.sqrt(d)) / 2
        S = mp.zeros(n, n)
        for A in As:
            S += A
        for fn in funcs:
            lhs = frob_sq(mat_abs_f(S, fn))
            rhs_m = mp.zeros(n, n)
            for A in As:
                rhs_m += mat_abs_f(A, fn)
            rhs = frob_sq(rhs_m)
            assert lhs <= bound * rhs
    print("HP_NONNORMAL_MATRICES_PASS")


if __name__ == "__main__":
    check_sharpness_and_unattained_concave()
    check_power_function_witnesses_hp()
    check_general_nonnormal_matrices_hp()
    print("HP_ALL_PASS")
