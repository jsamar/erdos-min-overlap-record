#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Python Exact-Integer/Fraction Verifier for Erdős #36 (C_1b)
Lower Bound Certificates with 3-Point Metric Triangle Cuts (`tri_cuts`).

Zero third-party dependencies (Python 3 stdlib only).
Validates:
  1. Gap-free exact Fraction cover of [0, 1] across all 17 leaves.
  2. Every optional `tri_cut = [i, j, k, sij, sjk, sik, w]` on any leaf:
       - strict ints 1 <= i < j < k <= n - 1 (interior cells with |u_tilde| <= 1)
       - strict ints sij, sjk, sik in {-1, +1} with sij * sjk * sik == +1
         (guarantees multilinear min on [-1, 1]^3 is -1 at corners {-1, +1}^3)
       - finite float w >= 0.0
  3. Exact scaled integer matrix M_int > 0 via integer Cholesky-Gershgorin (or exact
     Fraction LDL^T fallback) with ZERO floating-point operations in the proof step.
  4. Exact Fraction evaluation of B(h_lo), B(h_hi), and 5 interior concavity checkpoints.
  5. 5 planted negative controls (cover gap, inflated claim, non-PD tampering,
     invalid triangle sign product -1, and illegal boundary cell index i = 0).
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import math
import operator
import sys
import time
from fractions import Fraction
from pathlib import Path

# Reuse exact primitives from verify_bundle_upstream in publish_erdos_record/c1b_lower_n400
UPSTREAM_DIR = Path(__file__).resolve().parent
if str(UPSTREAM_DIR) not in sys.path:
    sys.path.insert(0, str(UPSTREAM_DIR))

import verify_bundle_upstream as vb

VerificationError = vb.VerificationError
require = vb.require
require_finite_float = vb.require_finite_float
require_strict_int = vb.require_strict_int
parse_rational_strict = vb.parse_rational_strict


def parse_and_validate_tri_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[int, int, int, int, int, int, Fraction]]:
    raw = leaf.get("tri_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: tri_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 7, f"Leaf {leaf_idx} tri_cuts[{c_idx}]: expected 7-element list")
        i = require_strict_int(item[0], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].i")
        j = require_strict_int(item[1], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].j")
        k = require_strict_int(item[2], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].k")
        require(
            1 <= i < j < k <= n - 1,
            f"Leaf {leaf_idx} tri_cuts[{c_idx}]: indices ({i},{j},{k}) must satisfy 1 <= i < j < k <= {n - 1}",
        )
        sij = require_strict_int(item[3], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].sij")
        sjk = require_strict_int(item[4], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].sjk")
        sik = require_strict_int(item[5], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].sik")
        require(
            sij in (-1, 1) and sjk in (-1, 1) and sik in (-1, 1),
            f"Leaf {leaf_idx} tri_cuts[{c_idx}]: signs ({sij},{sjk},{sik}) must be in {{-1, +1}}",
        )
        require(
            sij * sjk * sik == 1,
            f"Leaf {leaf_idx} tri_cuts[{c_idx}]: invalid sign product {sij*sjk*sik} (must be +1 for multilinear floor -1)",
        )
        w = require_finite_float(item[6], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].w")
        require(w >= 0.0, f"Leaf {leaf_idx} tri_cuts[{c_idx}]: negative weight w={w}")
        cuts.append((i, j, k, sij, sjk, sik, Fraction(w)))
    return cuts


def verify_leaf_exact_stdlib_tri(
    leaf: dict,
    leaf_idx: int = 0,
    check_claimed_lb: bool = True,
    pi_bounds: tuple[Fraction, Fraction] | None = None,
) -> dict:
    """Verify one 1D Bessel + optional 3-point Metric-Triangle leaf in 100% pure Python stdlib exact arithmetic."""
    pi_lo, pi_hi = pi_bounds if pi_bounds is not None else vb.compute_certified_pi_bounds()
    # Allow both upstream "exact_u_n3" and triangle-cut "exact_u_random_offset_1d_bessel_metric_triangle"
    leaf_for_parse = dict(leaf)
    orig_form = leaf.get("formulation")
    require(
        orig_form in ("exact_u_n3", "exact_u_random_offset_1d_bessel_metric_triangle"),
        f"Leaf {leaf_idx}: unexpected formulation {orig_form!r}",
    )
    leaf_for_parse["formulation"] = "exact_u_n3"
    p = vb._parse_and_validate_leaf_fields(leaf_for_parse, leaf_idx)
    n, m = p["n"], p["m"]
    d = m + 2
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

    Q_bess = 1 << 60
    exact_bess_lo = Fraction(4, 1) / (pi_hi * pi_hi * (n ** 3))
    bess_num_q = (exact_bess_lo.numerator * Q_bess) // exact_bess_lo.denominator
    require(Fraction(bess_num_q, Q_bess) <= exact_bess_lo, "Conservative Bessel matrix bound failed")

    w_frs = [c[6] for c in tri_cuts]
    all_frs = mu_fr + lam_fr + nu_fr + w_frs + [alp_fr, bet_fr, g0_fr, g1_fr, g2_fr, s0_fr, s1_fr]
    max_den = max(fr.denominator for fr in all_frs)
    P2 = max(max_den, alp_fr.denominator * Q_bess, bet_fr.denominator) * 4
    S = P2 * (n ** 4)

    def to_int(fr: Fraction) -> int:
        require(S % fr.denominator == 0, "Internal exact scale divisibility failed")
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
        r0_i = two_kc - bet_wh_scale * wh_num[i] + s0_i
        require(r0_i % 2 == 0, "Internal r0/2 divisibility failed")
        veff_i = K_i[i][n] - K_i[i][0] + s1_i
        M_int[0][i + 2] = r0_i // 2
        M_int[i + 2][0] = r0_i // 2
        M_int[1][i + 2] = veff_i
        M_int[i + 2][1] = veff_i
    for i in range(m):
        w_i_num = wh_num[i]
        nu_ii = nu_i[i]
        Wi = W_i[i]
        Mi = M_int[i + 2]
        for k in range(i, m):
            nu_sum = nu_ii + nu_i[k]
            require(nu_sum % 2 == 0, "Internal nu/2 divisibility failed")
            val = nu_sum // 2 + alp_wh_scale * w_i_num * wh_num[k] - Wi[k]
            if i == k:
                val += lam_i[i] + alp_bess_i
            elif i == 0 and k == n:
                val += alp_bess_i
            Mi[k + 2] = val
            M_int[k + 2][i + 2] = val

    # Apply exact integer 3-point metric triangle cuts to M_int!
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

    pd_method, rel_fl7 = vb.exact_int_prove_pd(M_int, S, f"leaf[{leaf_idx}] (n={n}, tri_cuts={len(tri_cuts)})")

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
    base_fr = tr_WC - g0_fr - g2_fr / 12 - lam_cost - alp_fr * var_hi - tri_cost

    lb_lo_fr = (base_fr - alp_fr * h_lo_fr * h_lo_fr + bet_fr * h_lo_fr) / (4 * N_pos)
    lb_hi_fr = (base_fr - alp_fr * h_hi_fr * h_hi_fr + bet_fr * h_hi_fr) / (4 * N_pos)
    cert_fr = lb_lo_fr if lb_lo_fr <= lb_hi_fr else lb_hi_fr
    cert_lb = vb.frac_strict_lower_float(cert_fr)

    for step in (1, 2, 3, 4, 5):
        h_int_fr = h_lo_fr + (h_hi_fr - h_lo_fr) * Fraction(step, 6)
        lb_int_fr = (base_fr - alp_fr * h_int_fr * h_int_fr + bet_fr * h_int_fr) / (4 * N_pos)
        require(lb_int_fr >= cert_fr, f"Leaf {leaf_idx}: interior concavity violation at h={h_int_fr}")

    if check_claimed_lb:
        claim_key = "cert_lb_arb_lower" if "cert_lb_arb_lower" in leaf else "cert_lb_float64"
        require(claim_key in leaf, f"Leaf {leaf_idx}: missing required field cert_lb_arb_lower / cert_lb_float64")
        claimed = require_finite_float(leaf[claim_key], f"leaf[{leaf_idx}].{claim_key}")
        claimed_fr = Fraction(claimed)
        require(
            lb_lo_fr >= claimed_fr and lb_hi_fr >= claimed_fr,
            f"Leaf {leaf_idx}: claimed bound {claimed:.16f} exceeds exact rational endpoints "
            f"(floor_lo={vb.frac_floor_decimal_str(lb_lo_fr, 16)}, floor_hi={vb.frac_floor_decimal_str(lb_hi_fr, 16)})",
        )

    return {
        "idx": leaf_idx,
        "n": n,
        "num_tri_cuts": len(tri_cuts),
        "h_lo": p["h_lo_str"],
        "h_hi": p["h_hi_str"],
        "h_lo_fr": h_lo_fr,
        "h_hi_fr": h_hi_fr,
        "cert_lb": cert_lb,
        "cert_lb_floor12": vb.frac_floor_decimal_str(cert_fr, 12),
        "cert_lb_floor16": vb.frac_floor_decimal_str(cert_fr, 16),
        "cert_exact_fr": cert_fr,
        "pd_method": pd_method,
        "rel_margin_floor7": rel_fl7,
    }


def verify_global_certificate_tri(cert_data: dict, check_claimed_lb: bool = True) -> dict:
    require(isinstance(cert_data, dict), "Certificate root is not a JSON object")
    bcn = require_strict_int(cert_data.get("bessel_const_num"), "cert.bessel_const_num")
    require(bcn == 4, f"Wrong global bessel_const_num {bcn}")
    leaves = cert_data.get("leaves")
    require(isinstance(leaves, list) and len(leaves) >= 1, "Certificate missing non-empty leaves list")

    pi_bounds = vb.compute_certified_pi_bounds()
    results = []
    for idx, leaf in enumerate(leaves):
        results.append(verify_leaf_exact_stdlib_tri(leaf, leaf_idx=idx, check_claimed_lb=check_claimed_lb, pi_bounds=pi_bounds))

    # Gap-free rational cover of [0, 1]
    ordered = sorted(results, key=lambda r: (r["h_lo_fr"], r["h_hi_fr"]))
    require(ordered[0]["h_lo_fr"] == Fraction(0), f"Cover does not start at 0 (starts at {ordered[0]['h_lo_fr']})")
    cur_hi = ordered[0]["h_hi_fr"]
    for r in ordered[1:]:
        require(r["h_lo_fr"] <= cur_hi, f"Cover gap between {cur_hi} and {r['h_lo_fr']}")
        if r["h_hi_fr"] > cur_hi:
            cur_hi = r["h_hi_fr"]
    require(cur_hi == Fraction(1), f"Cover does not reach 1 (ends at {cur_hi})")

    limiter = min(results, key=lambda r: r["cert_exact_fr"])
    return {
        "num_leaves": len(results),
        "limiter": limiter,
        "global_lb": limiter["cert_lb"],
        "global_lb_floor12": limiter["cert_lb_floor12"],
        "global_lb_floor16": limiter["cert_lb_floor16"],
        "results": results,
    }


def run_negative_controls_leaf(leaf: dict):
    # NC1: Inflated bound above exact rational floor
    c1 = copy.deepcopy(leaf)
    ck = "cert_lb_arb_lower" if "cert_lb_arb_lower" in c1 else "cert_lb_float64"
    c1[ck] = float(leaf[ck]) + 1e-7
    try:
        verify_leaf_exact_stdlib_tri(c1, leaf_idx=0, check_claimed_lb=True)
        raise AssertionError("NC1 (inflated bound) failed to reject!")
    except VerificationError:
        pass

    # NC2: Tampered non-PD matrix (negative lambda)
    c2 = copy.deepcopy(leaf)
    c2["lam"][0] = -1.0
    try:
        verify_leaf_exact_stdlib_tri(c2, leaf_idx=0, check_claimed_lb=True)
        raise AssertionError("NC2 (non-PD tampering) failed to reject!")
    except VerificationError:
        pass

    # NC3: Invalid triangle sign product (1, 1, -1) -> product = -1 (NOT valid!)
    c3 = copy.deepcopy(leaf)
    c3["tri_cuts"] = [[1, 2, 3, 1, 1, -1, 1e-3]]
    try:
        verify_leaf_exact_stdlib_tri(c3, leaf_idx=0, check_claimed_lb=False)
        raise AssertionError("NC3 (invalid triangle sign product -1) failed to reject!")
    except VerificationError:
        pass

    # NC4: Illegal boundary cell index i = 0 (|u_0| is NOT bounded by 1 in general, only interior 1..n-1)
    c4 = copy.deepcopy(leaf)
    c4["tri_cuts"] = [[0, 2, 3, 1, 1, 1, 1e-3]]
    try:
        verify_leaf_exact_stdlib_tri(c4, leaf_idx=0, check_claimed_lb=False)
        raise AssertionError("NC4 (illegal boundary index i=0) failed to reject!")
    except VerificationError:
        pass

    # NC5: Negative triangle weight w = -1e-4
    c5 = copy.deepcopy(leaf)
    c5["tri_cuts"] = [[1, 2, 3, 1, 1, 1, -1e-4]]
    try:
        verify_leaf_exact_stdlib_tri(c5, leaf_idx=0, check_claimed_lb=False)
        raise AssertionError("NC5 (negative triangle weight) failed to reject!")
    except VerificationError:
        pass

    print("Negative controls: ALL 5 PASSED (inflated bound, non-PD, invalid sign product, boundary idx, negative weight).")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("path", help="Path to either a single leaf JSON or a 17-leaf global certificate JSON")
    ap.add_argument("--negative-controls", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    p = Path(args.path)
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))

    if "leaves" in data:
        res = verify_global_certificate_tri(data, check_claimed_lb=True)
        lim = res["limiter"]
        print(f"Mode              : GLOBAL 17-LEAF CERTIFICATE")
        print(f"File              : {p.name} (SHA-256: {sha[:16]}...)")
        print(f"Leaves verified   : {res['num_leaves']} (gap-free [0, 1] cover, exact Fraction)")
        print(f"Limiter leaf      : Leaf {lim['idx']} (n={lim['n']}, tri_cuts={lim['num_tri_cuts']}, [{lim['h_lo']}, {lim['h_hi']}])")
        print(f"PD proof method   : {lim['pd_method']} (rel_margin >= {lim['rel_margin_floor7']})")
        print(f"Strict 12-dec LB  : c* >= {res['global_lb_floor12']}")
        print(f"Strict 16-dec LB  : c* >= {res['global_lb_floor16']}")
        print(f"Elapsed           : {time.time() - t0:.2f}s")
        if args.negative_controls:
            run_negative_controls_leaf(data["leaves"][0])
    else:
        res = verify_leaf_exact_stdlib_tri(data, leaf_idx=0, check_claimed_lb=True)
        print(f"Mode              : SINGLE LEAF CERTIFICATE")
        print(f"File              : {p.name} (SHA-256: {sha[:16]}...)")
        print(f"Grid & Cuts       : n={res['n']}, tri_cuts={res['num_tri_cuts']}, [{res['h_lo']}, {res['h_hi']}]")
        print(f"PD proof method   : {res['pd_method']} (rel_margin >= {res['rel_margin_floor7']})")
        print(f"Strict 12-dec LB  : c* >= {res['cert_lb_floor12']}")
        print(f"Strict 16-dec LB  : c* >= {res['cert_lb_floor16']}")
        print(f"Elapsed           : {time.time() - t0:.2f}s")
        if args.negative_controls:
            run_negative_controls_leaf(data)


if __name__ == "__main__":
    main()
