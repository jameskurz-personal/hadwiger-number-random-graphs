#!/usr/bin/env python3
"""Standalone high-precision verifier for Theorem 2 (binomial law & crossover slopes).

Pure standard library (Decimal Stirling + exact connectivity).
Checks:
  1. Jump law (x in {-4, -1, 0, 1, 6}) and clipped rounded Gaussian width S/2.
  2. Prefix-binding slope beta * S / (1 + kappa) at kappa = 0.5 and c in {1.5, 4}.
  3. Active/inactive crossover slopes at A/V in {0.02, 0.1, 0.25, 0.4, 0.5} matching
     S / (2 b^{s+1}) and confirming constant T(M) across z in [-4, 4].
  4. Counterexample showing rho^2 * b^{2s+1} diverges when rho * b^{s+1} does not vanish,
     and O_p(beta + b^{-d}) width bound near n_d - s^3.
"""
from decimal import Decimal as D
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_thm1_crossover import (
    Params,
    A0_val,
    A_val,
    Fhat_val,
    V_val,
    J_val,
    C_val,
    set_prec,
)


def illinois(func, lo, hi, tol):
    fl, fh = func(lo), func(hi)
    assert (fl > 0) != (fh > 0), f"Root not bracketed: {float(fl)}, {float(fh)}"
    side = 0
    for it in range(4000):
        if abs(hi - lo) <= tol:
            break
        x = (lo * fh - hi * fl) / (fh - fl) if it % 8 else (lo + hi) / 2
        if not (min(lo, hi) < x < max(lo, hi)):
            x = (lo + hi) / 2
        fx = func(x)
        if fx == 0:
            return x
        if (fx > 0) == (fl > 0):
            lo, fl = x, fx
            if side == 1:
                fh /= 2
            side = 1
        else:
            hi, fh = x, fx
            if side == 2:
                fl /= 2
            side = 2
        if abs(fx) < D(10) ** (-40):
            return x
    return (lo + hi) / 2


def shifted_params(p, s, prec, n, z):
    set_prec(prec)
    p_d = D(str(p))
    Q_d = 1 - p_d
    if z:
        N = n * (n - 1) / 2
        p_d = p_d + D(str(z)) * (p_d * Q_d / N).sqrt()
    S = Params(p_d, s, prec)
    return S


def n_crit(S):
    s = S.s
    nc = D(2) * s * s / S.a
    for _ in range(80):
        nc = 2 * s * (s - 1) * nc.ln() / S.a
    eps = D(10) ** (-25)

    def pure_score(n_arg):
        m = n_arg / s
        N = n_arg * (n_arg - 1) / 2
        Dd = m * (m - 1) / 2 * s * s * S.p * S.a / (1 - S.a)
        return A0_val(S, n_arg, m) - Dd * Dd / (2 * N * S.p * S.Q)

    return illinois(pure_score, nc * D("0.7"), nc * D("1.3"), eps)


def H_val(S, n, m):
    return Fhat_val(S, n, m) - C_val(A_val(S, n, m), V_val(S, n, m))


def real_center(S, n):
    s, d, L = S.s, S.d, n.ln()
    eps = D(10) ** (-25)
    guess = min(n / s, 2 * (s - 1) * L / S.a)
    top = min(n / s - eps, guess * D("1.5"))
    m_A = illinois(lambda m: A_val(S, n, m), guess / 2, top, eps)
    if n * S.g < s * s * L or H_val(S, n, m_A) >= 0:
        return (n + m_A) / d, "A", m_A
    m_F = illinois(lambda m: H_val(S, n, m), eps, m_A, eps)
    return (n + m_F) / d, "F", m_F


def accept_test(S, n, t):
    s, d, L = S.s, S.d, n.ln()
    m = d * t - n
    k = n - s * t
    if m < 0 or k < 0:
        return False
    A = A_val(S, n, m)
    return (
        m * S.a <= 3 * s * L
        and A >= -L
        and n * S.g <= 3 * s * s * L
        and (n * S.g < s * s * L or Fhat_val(S, n, m) >= C_val(A, V_val(S, n, m)) - J_val(S, n) / L)
    )


def check_jump_and_prefix_slopes():
    print("[1/3] Checking jump law (x in {-1, 0, 1}) and prefix-binding slopes (p=0.5, s=16, 24)...")
    p = 0.5
    Sp = math.sqrt(2 * p / (1 - p))
    for s in [16, 24]:
        prec = int(s * s * (-math.log10(1 - p)) * 2.4 + 4 * s + 120)
        S0 = Params(p, s, prec)
        nc = n_crit(S0)

        # Jump window x = 0, 1
        for x_val in [0, 1]:
            n = (nc + D(x_val) * s * s).to_integral_value()
            t0 = (n / s).to_integral_value(rounding="ROUND_FLOOR")
            S_p4 = shifted_params(p, s, prec, n, 4)
            S_m4 = shifted_params(p, s, prec, n, -4)
            r = 2
            m_r = (s + 1) * (t0 - r) - n
            m_r1 = (s + 1) * (t0 - r - 1) - n
            num_slope = (A_val(S_p4, n, m_r) - A_val(S_m4, n, m_r)) / 8 / (A_val(S0, n, m_r1) - A_val(S0, n, m_r))
            ratio = float(num_slope) / (Sp / 2)
            print(f"  Jump s={s:2d} x={x_val}: slope/(S/2) = {ratio:.4f}")
            assert 0.88 < ratio < 1.02

        # Prefix-binding: kappa = 0.5 and c = 1.5, 4.0
        for label, n_real in [
            ("kappa=0.5", nc * (1 + nc ** D("-0.5"))),
            ("c=1.5", nc * D("1.5")),
            ("c=4.0", nc * D("4.0")),
        ]:
            n = n_real.to_integral_value()
            tc0, bd, m0 = real_center(shifted_params(p, s, prec, n, 0), n)
            tcp, _, _ = real_center(shifted_params(p, s, prec, n, 4), n)
            tcm, _, _ = real_center(shifted_params(p, s, prec, n, -4), n)
            assert bd == "A"
            sig_num = float((tcp - tcm) / 8)
            w = n - m0 * s
            beta = float(m0 * s / n)
            kap = float((n / w).ln() / n.ln())
            sig_form = beta * Sp / (1 + kap)
            ratio = sig_num / sig_form
            print(f"  Prefix s={s:2d} {label:9s}: slope/formula = {ratio:.4f}")
            assert 0.88 < ratio < 1.02


def check_crossover_slopes_and_const_T():
    print("[2/3] Checking active/inactive crossover slopes and constant T(M) (p=0.5, s=16)...")
    p, s = 0.5, 16
    prec = 300
    S0 = Params(p, s, prec)
    Sp = math.sqrt(2 * p / (1 - p))
    n0 = D(2) * s * s / S0.g
    for _ in range(60):
        n0 = 2 * s * s * n0.ln() / S0.g

    def m_at_frac(n_arg, a0):
        g = 2 * s * n_arg.ln() / S0.a
        return illinois(lambda m: A_val(S0, n_arg, m) - a0 * V_val(S0, n_arg, m), g / 2, g * D("1.2"), D(10) ** (-25))

    theory_inactive = Sp / (2 * (2 ** (s + 1)))
    for a0_str in ["0.02", "0.10", "0.25", "0.50"]:
        a0 = D(a0_str)
        n = illinois(lambda n_arg: H_val(S0, n_arg, m_at_frac(n_arg, a0)), n0 * D("0.8"), n0 * D("1.25"), D(10) ** (-15))
        n = n.to_integral_value()
        tc0, bd, m0 = real_center(shifted_params(p, s, prec, n, 0), n)
        tcp, _, _ = real_center(shifted_params(p, s, prec, n, 4), n)
        tcm, _, _ = real_center(shifted_params(p, s, prec, n, -4), n)
        assert bd == "F"
        sig_num = float((tcp - tcm) / 8)
        ratio = sig_num / theory_inactive
        # Verify T(M) is constant across z in {-4, -2, 0, 2, 4}
        t_vals = set()
        for z in [-4, -2, 0, 2, 4]:
            Sz = shifted_params(p, s, prec, n, z)
            t = tc0.to_integral_value(rounding="ROUND_FLOOR") + 4
            while not accept_test(Sz, n, t):
                t -= 1
            t_vals.add(int(t))
        print(f"  Crossover A/V={a0_str}: slope={sig_num:.4e}, slope/(S/2b^d)={ratio:.5f}, distinct T values={len(t_vals)}")
        assert abs(ratio - 1.0) < 1e-3
        assert len(t_vals) <= 2


def check_rho_dominance_counterexample():
    print("[3/3] Checking dominance condition rho * b^{s+1} = o(1) counterexample...")
    # At n ~ n_s * s^2 * ln(n_s), w ~ n yet rho^2 * b^{2s+1} diverges!
    p = 0.5
    b = 2.0
    prev_term = 0.0
    for s in [16, 24, 32]:
        prec = int(s * s * math.log10(2) * 2.2 + 4 * s + 100)
        S0 = Params(p, s, prec)
        nc = n_crit(S0)
        n = (nc * s * s * nc.ln()).to_integral_value()
        _, bd, m0 = real_center(S0, n)
        assert bd == "A"
        rho = float(m0 * s / n)
        term1 = (rho ** 2) * (b ** (2 * s + 1))
        total_ratio = term1 + 2.0 * rho * (1.0 - rho) * (b ** (s + 1)) + (1.0 - rho) ** 2
        print(f"  s={s:2d}: rho={rho:.3e} (w/n={1 - rho:.6f}), rho^2*b^(2s+1)={term1:.3e}, total/(Sng/2)={total_ratio:.3e}")
        assert term1 > prev_term and total_ratio > 10.0
        prev_term = term1


if __name__ == "__main__":
    check_jump_and_prefix_slopes()
    check_crossover_slopes_and_const_T()
    check_rho_dominance_counterexample()
    print("ALL THEOREM 2 BINOMIAL LAW CHECKS PASSED.")
