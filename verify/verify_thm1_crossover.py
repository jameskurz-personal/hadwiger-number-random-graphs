#!/usr/bin/env python3
"""Standalone high-precision verifier for Theorem 1 (constrained-prefix crossover).

Pure standard library (Decimal Stirling + exact connected-component recurrence).
Checks:
  1. Simultaneous crossings across (p, s) in {(0.5, 8), (0.5, 16), (0.5, 32), (0.3, 32), (0.9, 24)}:
     V/(2J) / (s L) -> 1, actual shift / (V/(2J)) -> 1, F gain per step / J -> 1.
  2. Exact log-MGF eq. (3.3) agreement against exact conditional Bin(d, r) MGF to < 1e-28.
  3. Acceptance test around T (same-size step gain and F_hat vs F cap sign at (0.5, 16)).
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr
import math


def bernoulli_numbers(n_max):
    b_nums = [Fr(0)] * (n_max + 1)
    a_work = [Fr(0)] * (n_max + 1)
    for m in range(n_max + 1):
        a_work[m] = Fr(1, m + 1)
        for j in range(m, 0, -1):
            a_work[j - 1] = j * (a_work[j - 1] - a_work[j])
        b_nums[m] = a_work[0]
    return b_nums


BN = bernoulli_numbers(40)
HALF_LN_2PI = None


def set_prec(prec):
    global HALF_LN_2PI
    getcontext().prec = prec

    def arctan_inv(inv_x):
        x = D(1) / D(inv_x)
        term = x
        total = x
        k = 1
        eps = D(10) ** (-prec)
        while abs(term) > eps:
            term *= -x * x
            k += 2
            total += term / k
        return total

    pi = 4 * (4 * arctan_inv(5) - arctan_inv(239))
    HALF_LN_2PI = (2 * pi).ln() / 2


def ln_gamma_plus1(x):
    x = D(x) + 1
    prod = D(1)
    while x < 300:
        prod *= x
        x += 1
    res = (x - D("0.5")) * x.ln() - x + HALF_LN_2PI
    for k in range(1, 18):
        bk = BN[2 * k]
        res += (D(bk.numerator) / D(bk.denominator)) / (2 * k * (2 * k - 1)) / (x ** (2 * k - 1))
    return res - prod.ln()


def ell(z):
    return sum(z ** k / k for k in range(1, 8))


def eta_conn(j, q_prob):
    c = [None, D(1)]
    for n in range(2, j + 1):
        c.append(1 - sum(math.comb(n - 1, i - 1) * c[i] * (q_prob ** (i * (n - i))) for i in range(1, n)))
    return -c[j].ln()


class Params:
    def __init__(self, p, s, prec):
        set_prec(prec)
        self.p = D(str(p))
        self.s = s
        self.Q = 1 - self.p
        self.q = -self.Q.ln()
        self.d = s + 1
        self.a = self.Q ** (s * s)
        self.r = self.Q ** s
        self.R = 1 / self.r
        self.f = self.a * self.r
        self.g = self.a * self.r * self.r * self.Q
        self.es = eta_conn(s, self.Q)
        self.ed = eta_conn(s + 1, self.Q)
        self.lfs = ln_gamma_plus1(s)
        self.lfd = ln_gamma_plus1(s + 1)
        self.la = ell(self.a)
        self.lf = ell(self.f)
        self.lg = ell(self.g)


def A0_val(S, n, m):
    w = n - m * S.s
    return ln_gamma_plus1(n) - ln_gamma_plus1(w) - m * S.lfs - ln_gamma_plus1(m) - m * S.es - m * (m - 1) / 2 * S.la


def A_val(S, n, m):
    N = n * (n - 1) / 2
    Dd = m * (m - 1) / 2 * S.s * S.s * S.p * S.a / (1 - S.a)
    return A0_val(S, n, m) - Dd * Dd / (2 * N * S.p * S.Q)


def B_val(S, n, m):
    w = n - m * S.s
    k = w / S.d
    return ln_gamma_plus1(w) - k * S.lfd - ln_gamma_plus1(k) - k * S.ed - k * (k - 1) / 2 * S.lg


def F_val(S, n, m):
    k = (n - m * S.s) / S.d
    return A0_val(S, n, m) + B_val(S, n, m) - m * k * S.lf


def Fhat_val(S, n, m):
    s, d = S.s, S.d
    k = (n - m * s) / d
    N = n * (n - 1) / 2
    Dfull = S.p * (
        m * (m - 1) / 2 * s * s * S.a / (1 - S.a)
        + m * k * s * d * S.f / (1 - S.f)
        + k * (k - 1) / 2 * d * d * S.g / (1 - S.g)
    )
    return F_val(S, n, m) - Dfull * Dfull / (2 * N * S.p * S.Q)


def V_val(S, n, m):
    return m * (n - m * S.s) * S.a * S.a * S.r * (1 - S.r)


def J_val(S, n):
    return n * S.f


def C_val(A, V):
    diff = (V / 2).sqrt() - (max(A, D(0))).sqrt()
    return diff * diff if diff > 0 else D(0)


def secant(func, x0, x1, tol):
    f0, f1 = func(x0), func(x1)
    for _ in range(80):
        if f1 == f0:
            break
        x2 = x1 - f1 * (x1 - x0) / (f1 - f0)
        x0, f0 = x1, f1
        x1, f1 = x2, func(x2)
        if abs(x1 - x0) <= tol * max(D(1), abs(x1)):
            return x1
    raise RuntimeError("secant did not converge")


def find_simultaneous_crossing(p, s):
    dig = int(s * s * (-math.log10(1.0 - p)) * 1.18 + 3 * s + 70)
    S = Params(p, s, dig)
    tol = D(10) ** (-(dig - 25))

    def m_root(n):
        guess = 2 * s * n.ln() / S.a
        return secant(lambda m: A_val(S, n, m), guess * D("0.85"), guess * D("0.92"), tol)

    n0 = 2 * s * s / S.g
    for _ in range(60):
        n0 = 2 * s * s * n0.ln() / S.g
    n_star = secant(lambda n: Fhat_val(S, n, m_root(n)), n0 * D("0.85"), n0 * D("0.92"), tol)
    return S, n_star, m_root(n_star)


def check_simultaneous_crossings():
    print("[1/3] Checking simultaneous crossings and constrained-prefix shift...")
    cases = [(0.5, 8), (0.5, 16), (0.5, 32), (0.3, 32), (0.9, 24)]
    for p, s in cases:
        S, n, m_star = find_simultaneous_crossing(p, s)
        L = n.ln()
        V = V_val(S, n, m_star)
        J = J_val(S, n)
        v_over_2j = V / (2 * J)
        ratio_sl = float(v_over_2j / (s * L))

        # Exact real shift i* solving Fhat(t - i) = C(A(t - i), V(t - i))
        # Stepping t -> t - i replaces m by m - i * d.
        def h_shift(shift_i):
            m_i = m_star - shift_i * S.d
            return Fhat_val(S, n, m_i) - C_val(A_val(S, n, m_i), V_val(S, n, m_i))

        i_star = secant(h_shift, v_over_2j * D("0.85"), v_over_2j * D("1.05"), D(10) ** (-30))
        shift_ratio = float(i_star / v_over_2j)
        f_step = float((Fhat_val(S, n, m_star - S.d) - Fhat_val(S, n, m_star)) / J)
        a_step = float((A_val(S, n, m_star - S.d) - A_val(S, n, m_star)) / (S.d * s * L))
        print(
            f"  p={p:.1f} s={s:2d} log10(n)={float(n.log10()):6.1f} | "
            f"V/(2J)/(sL)={ratio_sl:.4f} | shift/(V/2J)={shift_ratio:.4f} | "
            f"dF/J={f_step:.4f} | dA/(dsL)={a_step:.4f}"
        )
        assert 0.85 < ratio_sl < 1.02, f"Unexpected V/(2J)/(sL)={ratio_sl}"
        assert 0.90 < shift_ratio < 1.05, f"Unexpected shift ratio={shift_ratio}"
        assert abs(f_step - 1.0) < 1e-3, f"Unexpected F step ratio={f_step}"
        assert 0.85 < a_step < 1.02, f"Unexpected A step ratio={a_step}"


def check_log_mgf_identity():
    print("[2/3] Checking exact conditional log-MGF eq. (3.3) to < 1e-28...")
    S_init, n_init, m_init = find_simultaneous_crossing(0.5, 16)
    # Re-evaluate at high precision (700 digits) to avoid cancellation in m*k * ln(1 + O(a))
    S = Params(0.5, 16, 700)
    n = D(str(n_init))
    m_star = D(str(m_init))
    w = n - m_star * S.s
    k = w / S.d
    V = V_val(S, n, m_star)
    # Exact log MGF of X = a(m w r - Y) conditioned on each of m*k independent Bin(d, r) < d
    for z_val in [-1, -0.5, 1, 3]:
        z = D(str(z_val))
        ez = (-z * S.a).exp()
        num = (1 - S.r + S.r * ez) ** S.d - (S.r ** S.d) * (ez ** S.d)
        den = 1 - S.r ** S.d
        exact_log_mgf = z * S.a * m_star * w * S.r + m_star * k * (num / den).ln()
        approx = (z + z * z / 2) * V
        err = abs(exact_log_mgf - approx)
        print(f"  z={z_val:4.1f} | |exact - (z + z^2/2)V| = {float(err):.3e}")
        assert err < D("1e-28"), f"Log-MGF discrepancy too large: {err}"


def check_corrected_cap_sign():
    print("[3/3] Checking F_hat vs F cap sign at p=0.5, s=16, n=floor(n_s)...")
    S = Params(0.5, 16, 160)
    nc = D(2) * 16 * 16 / S.a
    for _ in range(80):
        nc = 2 * 16 * 15 * nc.ln() / S.a

    def pure_score(n_arg):
        m_pure = n_arg / 16
        N = n_arg * (n_arg - 1) / 2
        Dd = m_pure * (m_pure - 1) / 2 * 256 * S.p * S.a / (1 - S.a)
        return A0_val(S, n_arg, m_pure) - Dd * Dd / (2 * N * S.p * S.Q)

    n_s = secant(pure_score, nc * D("0.85"), nc * D("1.15"), D(10) ** (-110))
    n_int = int(n_s)
    t_cap_plus1 = n_int // 16 + 1
    m_prime = 16 * t_cap_plus1 - n_int
    S_prev = Params(0.5, 15, 160)
    unit = J_val(S_prev, D(n_int)) / 16
    raw_ratio = float(F_val(S_prev, D(n_int), D(m_prime)) / unit)
    corr_ratio = float(Fhat_val(S_prev, D(n_int), D(m_prime)) / unit)
    print(f"  m'={m_prime} | uncorrected F/(J'/s)={raw_ratio:+.4f} | corrected F_hat/(J'/s)={corr_ratio:+.4f} (theory -{m_prime})")
    assert raw_ratio > 0, "Expected uncorrected F to have wrong positive sign at s=16"
    assert abs(corr_ratio + m_prime) < 0.05, f"Corrected F_hat did not match -m': {corr_ratio}"


if __name__ == "__main__":
    check_simultaneous_crossings()
    check_log_mgf_identity()
    check_corrected_cap_sign()
    print("ALL THEOREM 1 CROSSOVER CHECKS PASSED.")
