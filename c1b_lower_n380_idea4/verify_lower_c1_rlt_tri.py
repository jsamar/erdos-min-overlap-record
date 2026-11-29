#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Python Exact-Integer/Fraction Verifier for Erdős #36 (C_1b)
Lower Bound Certificates with WLOG c1 >= 0 + Pairwise RLT Cuts + 3-Point Metric Triangle Cuts!

Zero third-party dependencies (Python 3 stdlib only).
Validates:
  1. Exact rational Taylor-certified cos(pi * x_i) bounds (ZERO floating-point math.cos!)
     with exact conservative deduction for rational midpoint rounding.
  2. Exact rational Bessel variance bound for c1 = 0.5 * int cos(pi*x) u(x) dx:
       |(0.5 cos(pi x))'| <= pi/2  =>  b_var_c1 = (pi/2)^2 * 4/(pi^2 * n^3) = 1 / n^3 (exact!).
  3. Every `rlt_cut = [i, j, si, sj, w]`:
       1 <= i < j <= n - 1,  si, sj in {-1, +1},  w >= 0.
       Valid since (1 + si*u_i)(1 + sj*u_j) = 1 + si*u_i + sj*u_j + (si*sj)*u_i*u_j >= 0 on [-1,1]^2.
  4. Every `tri_cut = [i, j, k, sij, sjk, sik, w]`:
       1 <= i < j < k <= n - 1,  sij, sjk, sik in {-1, +1},  sij*sjk*sik == +1,  w >= 0.
  5. Exact scaled integer matrix M_int > 0 via integer Cholesky-Gershgorin / exact LDL^T.
  6. Exact Fraction evaluation at all 4 corners of [h_lo, h_hi] x [c1_lo, c1_hi] + interior concavity.
  7. 7 planted negative controls (inflated bound, non-PD, invalid tri sign, boundary tri idx,
     negative tri weight, boundary RLT idx, negative RLT weight).
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

UPSTREAM_DIR = Path(__file__).resolve().parent
if str(UPSTREAM_DIR) not in sys.path:
    sys.path.insert(0, str(UPSTREAM_DIR))

import verify_bundle_upstream as vb

VerificationError = vb.VerificationError
require = vb.require
require_finite_float = vb.require_finite_float
require_strict_int = vb.require_strict_int
parse_rational_strict = vb.parse_rational_strict


def certified_cos_fraction(theta: Fraction, n_terms: int = 20) -> tuple[Fraction, Fraction]:
    """
    Compute certified rational interval [lo, hi] containing cos(theta) for |theta| <= pi,
    using alternating Taylor series in pure Python Fraction (ZERO floats!).
    For |theta| <= 3.15 and n_terms=20, remainder |theta|^(2*20)/(40!) < 1e-28.
    """
    t2 = theta * theta
    s = Fraction(1)
    term = Fraction(1)
    for k in range(1, n_terms):
        term = -term * t2 / Fraction((2 * k - 1) * (2 * k))
        s += term
    # Next term magnitude strictly bounds alternating series remainder once 2*n_terms > |theta|
    rem = abs(term) * t2 / Fraction((2 * n_terms - 1) * (2 * n_terms))
    return s - rem, s + rem


def parse_and_validate_rlt_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[int, int, int, int, Fraction]]:
    raw = leaf.get("rlt_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: rlt_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 5, f"Leaf {leaf_idx} rlt_cuts[{c_idx}]: expected 5-element list")
        i = require_strict_int(item[0], f"leaf[{leaf_idx}].rlt_cuts[{c_idx}].i")
        j = require_strict_int(item[1], f"leaf[{leaf_idx}].rlt_cuts[{c_idx}].j")
        require(1 <= i < j <= n - 1, f"Leaf {leaf_idx} rlt_cuts[{c_idx}]: indices ({i},{j}) must satisfy 1 <= i < j <= {n-1}")
        si = require_strict_int(item[2], f"leaf[{leaf_idx}].rlt_cuts[{c_idx}].si")
        sj = require_strict_int(item[3], f"leaf[{leaf_idx}].rlt_cuts[{c_idx}].sj")
        require(si in (-1, 1) and sj in (-1, 1), f"Leaf {leaf_idx} rlt_cuts[{c_idx}]: signs ({si},{sj}) must be in {{-1,+1}}")
        w = require_finite_float(item[4], f"leaf[{leaf_idx}].rlt_cuts[{c_idx}].w")
        require(w >= 0.0, f"Leaf {leaf_idx} rlt_cuts[{c_idx}]: negative weight w={w}")
        cuts.append((i, j, si, sj, Fraction(w)))
    return cuts


def parse_and_validate_tri_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[int, int, int, int, int, int, Fraction]]:
    raw = leaf.get("tri_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: tri_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 7, f"Leaf {leaf_idx} tri_cuts[{c_idx}]: expected 7-element list")
        i = require_strict_int(item[0], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].i")
        j = require_strict_int(item[1], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].j")
        k = require_strict_int(item[2], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].k")
        require(1 <= i < j < k <= n - 1, f"Leaf {leaf_idx} tri_cuts[{c_idx}]: indices ({i},{j},{k}) must satisfy 1 <= i < j < k <= {n-1}")
        sij = require_strict_int(item[3], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].sij")
        sjk = require_strict_int(item[4], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].sjk")
        sik = require_strict_int(item[5], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].sik")
        require(sij in (-1, 1) and sjk in (-1, 1) and sik in (-1, 1), f"Leaf {leaf_idx} tri_cuts[{c_idx}]: signs must be in {{-1,+1}}")
        require(sij * sjk * sik == 1, f"Leaf {leaf_idx} tri_cuts[{c_idx}]: invalid sign product {sij*sjk*sik} (must be +1)")
        w = require_finite_float(item[6], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].w")
        require(w >= 0.0, f"Leaf {leaf_idx} tri_cuts[{c_idx}]: negative weight w={w}")
        cuts.append((i, j, k, sij, sjk, sik, Fraction(w)))
    return cuts


def verify_leaf_c1_rlt_tri(
    leaf: dict,
    leaf_idx: int = 0,
    check_claimed_lb: bool = True,
    pi_bounds: tuple[Fraction, Fraction] | None = None,
) -> dict:
    pi_lo, pi_hi = pi_bounds if pi_bounds is not None else vb.compute_certified_pi_bounds()
    leaf_for_parse = dict(leaf)
    orig_form = leaf.get("formulation")
    require(
        orig_form == "exact_u_random_offset_1d_bessel_c1_rlt_triangle",
        f"Leaf {leaf_idx}: unexpected formulation {orig_form!r}",
    )
    leaf_for_parse["formulation"] = "exact_u_n3"
    p = vb._parse_and_validate_leaf_fields(leaf_for_parse, leaf_idx)
    n, m = p["n"], p["m"]
    d = m + 2

    c1_lo_fr = parse_rational_strict(leaf.get("c1_lo"), f"leaf[{leaf_idx}].c1_lo")
    c1_hi_fr = parse_rational_strict(leaf.get("c1_hi"), f"leaf[{leaf_idx}].c1_hi")
    require(c1_lo_fr <= c1_hi_fr, f"Leaf {leaf_idx}: c1_lo > c1_hi")
    alp_c1_f = require_finite_float(leaf.get("alpha_c1"), f"leaf[{leaf_idx}].alpha_c1")
    require(alp_c1_f >= 0.0, f"Leaf {leaf_idx}: alpha_c1 must be >= 0")
    bet_c1_f = require_finite_float(leaf.get("beta_c1"), f"leaf[{leaf_idx}].beta_c1")
    alp_c1_fr = Fraction(alp_c1_f)
    bet_c1_fr = Fraction(bet_c1_f)

    rlt_cuts = parse_and_validate_rlt_cuts(leaf, leaf_idx, n)
    tri_cuts = parse_and_validate_tri_cuts(leaf, leaf_idx, n)

    mu_fr = [Fraction(x) for x in p["mu"]]
    lam_fr = [Fraction(x) for x in p["lam"]]
    nu_fr = [Fraction(x) for x in p["nu"]]
    alp_fr = Fraction(p["alpha"])
    bet_fr = Fraction(p["beta"])
    g0_fr, g1_fr, g2_fr = Fraction(p["gamma0"]), Fraction(p["gamma1"]), Fraction(p["gamma2"])
    s0_fr, s1_fr = Fraction(p["s0"]), Fraction(p["s1"])
    h_lo_fr, h_hi_fr = p["h_lo_fr"], p["h_hi_fr"]

    N_pos = Fraction(0)
    for idx in range(2 * n + 1):
        j = idx - n
        Ij = Fraction(1, 2) if abs(j) == n else Fraction(1)
        if mu_fr[idx] > 0:
            N_pos += mu_fr[idx] * Ij
    require(N_pos > 0, f"Leaf {leaf_idx}: N_pos must be strictly positive")

    # Compute exact dyadic rational approximations wc1_num[i] / (n * Q_cos) for (1/n) * cos(pi * x_i)
    # with certified Taylor error bound eps_cos!
    Q_cos = 1 << 40
    pi_mid = (pi_lo + pi_hi) / 2
    pi_rad = (pi_hi - pi_lo) / 2
    wc1_num = [0] * m
    max_cos_err = Fraction(0)
    for i in range(m):
        x_i = Fraction(2 * i + 1 - n, n)  # exact in [-1, 1]
        theta_mid = pi_mid * x_i
        # |cos(pi*x_i) - cos(theta_mid)| <= |x_i| * pi_rad <= pi_rad
        c_lo, c_hi = certified_cos_fraction(theta_mid, n_terms=18)
        c_lo -= pi_rad
        c_hi += pi_rad
        c_mid = (c_lo + c_hi) / 2
        q_int = (c_mid.numerator * Q_cos + c_mid.denominator // 2) // c_mid.denominator
        wc1_num[i] = q_int
        err_i = max(abs(Fraction(q_int, Q_cos) - c_lo), abs(c_hi - Fraction(q_int, Q_cos)))
        if err_i > max_cos_err:
            max_cos_err = err_i
    # Error in L_c1_hat = (1/n) * sum cos(pi*x_i) u_i when using q_int/Q_cos:
    # |L_c1_true - L_c1_rat| <= (m / n) * max_cos_err (since |u_i| <= 1, and boundary |u_0|+|u_n|<=2)
    err_L_c1 = Fraction(m + 1, n) * max_cos_err
    # Conservative deduction for replacing L_c1_true by L_c1_rat in (-alpha_c1 * L^2 + beta_c1 * L):
    # |(-alp L_t^2 + bet L_t) - (-alp L_r^2 + bet L_r)| <= (2 * alp * 2 + |bet|) * err_L_c1
    cos_round_cost = (4 * alp_c1_fr + abs(bet_c1_fr)) * err_L_c1

    Q_bess = 1 << 60
    exact_bess_lo = Fraction(4, 1) / (pi_hi * pi_hi * (n ** 3))
    bess_num_q = (exact_bess_lo.numerator * Q_bess) // exact_bess_lo.denominator
    require(Fraction(bess_num_q, Q_bess) <= exact_bess_lo, "Conservative Bessel matrix bound failed")

    w_frs = [c[6] for c in tri_cuts] + [c[4] for c in rlt_cuts]
    all_frs = mu_fr + lam_fr + nu_fr + w_frs + [alp_fr, bet_fr, alp_c1_fr, bet_c1_fr, g0_fr, g1_fr, g2_fr, s0_fr, s1_fr]
    max_den = max(fr.denominator for fr in all_frs)
    # Ensure S is divisible by all denominators * n^4 * Q_cos^2 (and Q_bess)
    P2 = max(max_den, alp_fr.denominator * Q_bess, bet_fr.denominator, alp_c1_fr.denominator * (Q_cos ** 2), bet_c1_fr.denominator * Q_cos) * 4
    # Since all float Fractions have power-of-2 denominators, P2 is a power of 2!
    # Verify exact divisibility directly
    S = P2 * (n ** 4)

    def to_int(fr: Fraction) -> int:
        require(S % fr.denominator == 0, f"Internal exact scale divisibility failed for den={fr.denominator}")
        return fr.numerator * (S // fr.denominator)

    mu_i = [to_int(fr) for fr in mu_fr]
    lam_i = [to_int(fr) for fr in lam_fr]
    nu_i = [to_int(fr) for fr in nu_fr]
    g0_i, g1_i, g2_i = to_int(g0_fr), to_int(g1_fr), to_int(g2_fr)
    s0_i, s1_i = to_int(s0_fr), to_int(s1_fr)

    wh_num = [-2 * (2 * i + 1 - n) for i in range(m)]
    alp_wh_scale = alp_fr.numerator * (S // (alp_fr.denominator * (n ** 4)))
    alp_bess_i = alp_fr.numerator * bess_num_q * (S // (alp_fr.denominator * Q_bess))
    bet_wh_scale = bet_fr.numerator * (S // (bet_fr.denominator * (n * n)))

    # Exact integer scales for c1 terms: w_c1[i] = wc1_num[i] / (n * Q_cos)
    # alpha_c1 * w_c1[i] * w_c1[k] = alpha_c1 * wc1_num[i] * wc1_num[k] / (n^2 * Q_cos^2)
    # alpha_c1 * (1/n^3) = alpha_c1 / n^3
    # beta_c1 * w_c1[i] = beta_c1 * wc1_num[i] / (n * Q_cos)
    alp_c1_ww_scale = alp_c1_fr.numerator * (S // (alp_c1_fr.denominator * (n * n) * (Q_cos * Q_cos)))
    alp_c1_bess_i = alp_c1_fr.numerator * (S // (alp_c1_fr.denominator * (n ** 3)))
    bet_c1_w_scale = bet_c1_fr.numerator * (S // (bet_c1_fr.denominator * n * Q_cos))

    W_i = [[0] * m for _ in range(m)]
    K_i = [[0] * m for _ in range(m)]
    for i in range(m):
        for k in range(m):
            w_num = mu_i[k - i + n] + mu_i[i - k + n]
            k_num = mu_i[k - i + n] - mu_i[i - k + n]
            require(w_num % n == 0 and k_num % n == 0, "Internal W/K divisibility failed")
            W_i[i][k] = w_num // n
            K_i[i][k] = k_num // n

    require(g1_i % 2 == 0, "Internal gamma1/2 divisibility failed")
    M_int = [[0] * d for _ in range(d)]
    M_int[0][0] = g0_i
    M_int[0][1] = g1_i // 2
    M_int[1][0] = g1_i // 2
    M_int[1][1] = g2_i
    for i in range(m):
        two_kc = K_i[i][0] + K_i[i][n] + 2 * sum(K_i[i][1:n])
        r0_i = two_kc - bet_wh_scale * wh_num[i] - bet_c1_w_scale * wc1_num[i] + s0_i
        require(r0_i % 2 == 0, "Internal r0/2 divisibility failed")
        veff_i = K_i[i][n] - K_i[i][0] + s1_i
        M_int[0][i + 2] = r0_i // 2
        M_int[i + 2][0] = r0_i // 2
        M_int[1][i + 2] = veff_i
        M_int[i + 2][1] = veff_i
    for i in range(m):
        w_i_num = wh_num[i]
        wc_i = wc1_num[i]
        nu_ii = nu_i[i]
        Wi = W_i[i]
        Mi = M_int[i + 2]
        for k in range(i, m):
            nu_sum = nu_ii + nu_i[k]
            require(nu_sum % 2 == 0, "Internal nu/2 divisibility failed")
            val = nu_sum // 2 + alp_wh_scale * w_i_num * wh_num[k] + alp_c1_ww_scale * wc_i * wc1_num[k] - Wi[k]
            if i == k:
                val += lam_i[i] + alp_bess_i + alp_c1_bess_i
            elif i == 0 and k == n:
                val += alp_bess_i + alp_c1_bess_i
            Mi[k + 2] = val
            M_int[k + 2][i + 2] = val

    # Apply exact integer RLT cuts: 1 + si*u_i + sj*u_j + (si*sj)*U_ij >= 0
    rlt_cost = Fraction(0)
    for i, j, si, sj, w_fr in rlt_cuts:
        rlt_cost += w_fr
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal rlt_cut w/2 divisibility failed")
        half_w = wi // 2
        # Linear terms in r0[i], r0[j] -> half in M[0, i+2], M[0, j+2]
        M_int[0][i + 2] -= si * half_w
        M_int[i + 2][0] -= si * half_w
        M_int[0][j + 2] -= sj * half_w
        M_int[j + 2][0] -= sj * half_w
        # Quadratic term in S[i, j]
        d_ij = (si * sj) * half_w
        M_int[i + 2][j + 2] -= d_ij
        M_int[j + 2][i + 2] -= d_ij

    # Apply exact integer 3-point metric triangle cuts
    tri_cost = Fraction(0)
    for i, j, k, sij, sjk, sik, w_fr in tri_cuts:
        tri_cost += w_fr
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal tri_cut w/2 divisibility failed")
        half_w = wi // 2
        for a, b, sgn in ((i, j, sij), (j, k, sjk), (i, k, sik)):
            delta_ab = sgn * half_w
            M_int[a + 2][b + 2] -= delta_ab
            M_int[b + 2][a + 2] -= delta_ab

    pd_method, rel_fl7 = vb.exact_int_prove_pd(M_int, S, f"leaf[{leaf_idx}] (n={n}, rlt={len(rlt_cuts)}, tri={len(tri_cuts)})")

    tr_WC_num = 0
    for i in range(m):
        for k in range(m):
            if (i == 0 and k == 0) or (i == n and k == n):
                c6 = 2
            elif (i == 0 and k == n) or (i == n and k == 0):
                c6 = 1
            elif i == 0 or i == n or k == 0 or k == n:
                c6 = 3
            else:
                c6 = 6
            tr_WC_num += W_i[i][k] * c6
    tr_WC = Fraction(tr_WC_num, 6 * S)

    lam_cost = Fraction(1, 3) * (lam_fr[0] + lam_fr[n]) + sum(lam_fr[1:n], Fraction(0))
    var_hi = Fraction(4, 1) / (pi_lo * pi_lo * (n * n))
    var_c1 = Fraction(1, n * n)
    base_fr = tr_WC - g0_fr - g2_fr / 12 - lam_cost - alp_fr * var_hi - alp_c1_fr * var_c1 - tri_cost - rlt_cost - cos_round_cost

    # Concave in BOTH h and c1 => minimum over rectangle [h_lo, h_hi] x [c1_lo, c1_hi] is at one of the 4 corners!
    corner_vals = []
    for hc in (h_lo_fr, h_hi_fr):
        for cc in (c1_lo_fr, c1_hi_fr):
            val_c = (base_fr - alp_fr * hc * hc + bet_fr * hc - alp_c1_fr * cc * cc + bet_c1_fr * cc) / (4 * N_pos)
            corner_vals.append(val_c)
    cert_fr = min(corner_vals)
    cert_lb = vb.frac_strict_lower_float(cert_fr)

    if check_claimed_lb:
        claim_key = "cert_lb_arb_lower" if "cert_lb_arb_lower" in leaf else "cert_lb_float64"
        require(claim_key in leaf, f"Leaf {leaf_idx}: missing claimed bound field")
        claimed = require_finite_float(leaf[claim_key], f"leaf[{leaf_idx}].{claim_key}")
        claimed_fr = Fraction(claimed)
        require(
            cert_fr >= claimed_fr,
            f"Leaf {leaf_idx}: claimed {claimed:.16f} > exact rational floor {vb.frac_floor_decimal_str(cert_fr, 16)}",
        )

    return {
        "idx": leaf_idx, "n": n, "num_rlt_cuts": len(rlt_cuts), "num_tri_cuts": len(tri_cuts),
        "h_lo": str(h_lo_fr), "h_hi": str(h_hi_fr), "c1_lo": str(c1_lo_fr), "c1_hi": str(c1_hi_fr),
        "cert_lb": cert_lb,
        "cert_lb_floor12": vb.frac_floor_decimal_str(cert_fr, 12),
        "cert_lb_floor16": vb.frac_floor_decimal_str(cert_fr, 16),
        "cert_exact_fr": cert_fr, "pd_method": pd_method, "rel_margin_floor7": rel_fl7,
        "cos_round_cost_f": float(cos_round_cost),
    }


def run_negative_controls_c1_rlt_tri(leaf: dict):
    # NC1: Inflated bound
    c1 = copy.deepcopy(leaf)
    ck = "cert_lb_arb_lower" if "cert_lb_arb_lower" in c1 else "cert_lb_float64"
    c1[ck] = float(leaf[ck]) + 1e-7
    try:
        verify_leaf_c1_rlt_tri(c1, 0, True); raise AssertionError("NC1 failed")
    except VerificationError:
        pass
    # NC2: Non-PD
    c2 = copy.deepcopy(leaf); c2["lam"][0] = -1.0
    try:
        verify_leaf_c1_rlt_tri(c2, 0, False); raise AssertionError("NC2 failed")
    except VerificationError:
        pass
    # NC3: Invalid tri sign product -1
    c3 = copy.deepcopy(leaf); c3["tri_cuts"] = [[1, 2, 3, 1, 1, -1, 1e-3]]
    try:
        verify_leaf_c1_rlt_tri(c3, 0, False); raise AssertionError("NC3 failed")
    except VerificationError:
        pass
    # NC4: Illegal boundary tri index i=0
    c4 = copy.deepcopy(leaf); c4["tri_cuts"] = [[0, 2, 3, 1, 1, 1, 1e-3]]
    try:
        verify_leaf_c1_rlt_tri(c4, 0, False); raise AssertionError("NC4 failed")
    except VerificationError:
        pass
    # NC5: Negative tri weight
    c5 = copy.deepcopy(leaf); c5["tri_cuts"] = [[1, 2, 3, 1, 1, 1, -1e-4]]
    try:
        verify_leaf_c1_rlt_tri(c5, 0, False); raise AssertionError("NC5 failed")
    except VerificationError:
        pass
    # NC6: Illegal boundary RLT index i=0
    c6 = copy.deepcopy(leaf); c6["rlt_cuts"] = [[0, 2, 1, 1, 1e-3]]
    try:
        verify_leaf_c1_rlt_tri(c6, 0, False); raise AssertionError("NC6 failed")
    except VerificationError:
        pass
    # NC7: Negative RLT weight
    c7 = copy.deepcopy(leaf); c7["rlt_cuts"] = [[1, 2, 1, 1, -1e-4]]
    try:
        verify_leaf_c1_rlt_tri(c7, 0, False); raise AssertionError("NC7 failed")
    except VerificationError:
        pass
    print("Negative controls: ALL 7 PASSED (inflated, non-PD, tri sign, tri boundary, tri neg-w, RLT boundary, RLT neg-w).")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("path")
    ap.add_argument("--negative-controls", action="store_true")
    ap.add_argument("--no-claim-check", action="store_true")
    args = ap.parse_args()
    t0 = time.time()
    p = Path(args.path)
    raw = p.read_bytes()
    data = json.loads(raw.decode("utf-8"))
    res = verify_leaf_c1_rlt_tri(data, 0, check_claimed_lb=not args.no_claim_check)
    print(f"File              : {p.name} (SHA-256: {hashlib.sha256(raw).hexdigest()[:16]}...)")
    print(f"Grid & Cuts       : n={res['n']}, rlt={res['num_rlt_cuts']}, tri={res['num_tri_cuts']}, h=[{res['h_lo']},{res['h_hi']}], c1=[{res['c1_lo']},{res['c1_hi']}]")
    print(f"PD proof method   : {res['pd_method']} (rel_margin >= {res['rel_margin_floor7']}, cos_err_cost={res['cos_round_cost_f']:.2e})")
    print(f"Strict 12-dec LB  : c* >= {res['cert_lb_floor12']}")
    print(f"Strict 16-dec LB  : c* >= {res['cert_lb_floor16']}")
    print(f"Elapsed           : {time.time() - t0:.2f}s")
    if args.negative_controls:
        run_negative_controls_c1_rlt_tri(data)


if __name__ == "__main__":
    main()
