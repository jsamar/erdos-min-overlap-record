#!/usr/bin/env python3
"""
Zero-float pure-Python stdlib verifier for Pure-h v4 certificates (`verify_lower_pure_h_v4.py`).

Extends `verify_lower_pure_h_v3.py` with 100% exact `Fraction` verification of the
diagonal-slack + Bernoulli subadditivity + variance-recovery refinement (Eq. 1-7):
  - Exact lag-0 identity:         sum_i E(c_i^2 - Z_i^2) = 2 n S_0
  - Exact Bernoulli subadditivity: S_j + S_{-j} <= 6 j S_0   (j >= 1)
  - Exact moment variance gain:   G = (2 / (5 n^2)) * (q_0 / (2 + q_0)) * (4 / (3 n))
  - Exact threshold combination:  (N - 2 sum x_j) * Omega >= N*L + (alpha*G - E_theta)/4 + r/(3n)

ZERO floats enter any bound comparison or PD check.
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

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_lower_pure_h_v3 as v3


def _to_exact_frac(val, label: str) -> Fraction:
    if isinstance(val, str):
        return Fraction(val)
    if isinstance(val, (int, float)) and not isinstance(val, bool):
        v3.require_finite_float(val, label)
        return Fraction(val)
    raise v3.VerificationError(f"Expected rational string or finite number for {label}")


def verify_v4_subadd_exact(leaf: dict, base_res: dict, leaf_idx: int) -> Fraction:
    """Verify optional leaf['v4_subadd'] in 100% exact Fraction arithmetic and return certified LB Fraction."""
    cert_fr: Fraction = base_res["cert_exact_fr"]
    w = leaf.get("v4_subadd")
    if not w:
        return cert_fr

    n = int(base_res["n"])
    mu = [_to_exact_frac(v, f"leaf[{leaf_idx}].mu[{k}]") for k, v in enumerate(leaf["mu"])]
    lam = [_to_exact_frac(v, f"leaf[{leaf_idx}].lam[{i}]") for i, v in enumerate(leaf["lam"])]
    alpha = _to_exact_frac(leaf["alpha"], f"leaf[{leaf_idx}].alpha")
    v3.require(len(mu) == 2 * n + 1 and len(lam) == n + 1, f"leaf[{leaf_idx}]: mu/lam length mismatch")
    v3.require(alpha >= 0, f"leaf[{leaf_idx}]: alpha < 0")

    N_plus = Fraction(0)
    for k in range(2 * n + 1):
        I_k = Fraction(1, 2) if abs(k - n) == n else Fraction(1)
        if mu[k] > 0:
            N_plus += I_k * mu[k]
    v3.require(N_plus > 0, f"leaf[{leaf_idx}]: N_plus <= 0")

    U_cap = _to_exact_frac(w.get("U_cap", "381/1000"), f"leaf[{leaf_idx}].v4_subadd.U_cap")
    v3.require(U_cap > 0 and U_cap < Fraction(1, 2), f"leaf[{leaf_idx}]: invalid U_cap={U_cap}")

    q0 = Fraction(1) - 2 * U_cap - Fraction(2, 3 * n)
    v3.require(n * q0 > 4, f"leaf[{leaf_idx}]: n*q0 <= 4 (required for 1-q >= 4/(3n) & 2n S_0 >= 2/3)")
    G = Fraction(2, 5 * n * n) * (q0 / (2 + q0)) * Fraction(4, 3 * n)

    theta = _to_exact_frac(w["theta"], f"leaf[{leaf_idx}].v4_subadd.theta")
    v3.require(theta >= 0, f"leaf[{leaf_idx}]: theta < 0")

    E_theta = Fraction(0)
    for i in range(n + 1):
        c_i = Fraction(1, 3) if (i == 0 or i == n) else Fraction(1)
        if theta > lam[i]:
            E_theta += (theta - lam[i]) * c_i

    neg_mu0 = -mu[n] if mu[n] < 0 else Fraction(0)
    b0 = Fraction(n, 2) * theta + neg_mu0

    seen_lags = set()
    sum_x = Fraction(0)
    sum_6jx = Fraction(0)
    for item in w.get("x_lags", []):
        v3.require(isinstance(item, list) and len(item) == 2, f"leaf[{leaf_idx}]: bad x_lags entry")
        j = v3.require_strict_int(item[0], f"leaf[{leaf_idx}].x_lags.j")
        xj = _to_exact_frac(item[1], f"leaf[{leaf_idx}].x_lags.x[{j}]")
        v3.require(1 <= j < n, f"leaf[{leaf_idx}]: lag j={j} out of range 1..{n-1}")
        v3.require(j not in seen_lags, f"leaf[{leaf_idx}]: duplicate lag j={j}")
        seen_lags.add(j)
        v3.require(xj >= 0, f"leaf[{leaf_idx}]: x[{j}] < 0")
        v3.require(xj <= mu[n + j] and xj <= mu[n - j], f"leaf[{leaf_idx}]: x[{j}] exceeds min(mu[+j], mu[-j])")
        sum_x += xj
        sum_6jx += 6 * j * xj

    r_rem = b0 - sum_6jx
    v3.require(r_rem >= 0, f"leaf[{leaf_idx}]: negative residual budget r_rem={r_rem}")

    denom = N_plus - 2 * sum_x
    v3.require(denom > 0, f"leaf[{leaf_idx}]: non-positive v4 denominator {denom}")

    numer = N_plus * cert_fr + (alpha * G - E_theta) / 4 + r_rem / (3 * n)
    v4_fr = numer / denom
    if v4_fr > U_cap:
        v4_fr = U_cap

    final_fr = v4_fr if v4_fr > cert_fr else cert_fr
    if "cert_lb_v4_float64" in leaf:
        claimed_v4 = Fraction(v3.require_finite_float(leaf["cert_lb_v4_float64"], f"leaf[{leaf_idx}].cert_lb_v4_float64"))
        v3.require(
            final_fr >= claimed_v4,
            f"leaf[{leaf_idx}]: claimed v4 bound {float(claimed_v4):.16f} > exact {v3.frac_floor_decimal_str(final_fr, 16)}",
        )
    return final_fr


def _strip_v4_keys(leaf: dict) -> dict:
    return {k: v for k, v in leaf.items() if k not in ("v4_subadd", "cert_lb_v4_float64")}


def verify_global_v4(data: dict, check_claimed_lb: bool = True) -> dict:
    v3.require(isinstance(data, dict) and isinstance(data.get("leaves"), list) and len(data["leaves"]) > 0, "Missing leaves")
    pi_bounds = v3.compute_certified_pi_bounds()
    cur_h = Fraction(0)
    min_fr = None
    min_idx = -1
    leaf_results = []
    for idx, leaf in enumerate(data["leaves"]):
        base_res = v3.verify_leaf_pure_h(_strip_v4_keys(leaf), leaf_idx=idx, check_claimed_lb=check_claimed_lb, pi_bounds=pi_bounds)
        v3.require(base_res["h_lo_fr"] == cur_h, f"Leaf {idx} gap/overlap: expected h_lo={cur_h}, got {base_res['h_lo_fr']}")
        cur_h = base_res["h_hi_fr"]
        final_fr = verify_v4_subadd_exact(leaf, base_res, idx)
        base_res["cert_v4_exact_fr"] = final_fr
        base_res["cert_v4_floor16"] = v3.frac_floor_decimal_str(final_fr, 16)
        base_res["cert_v4_floor25"] = v3.frac_floor_decimal_str(final_fr, 25)
        leaf_results.append(base_res)
        if min_fr is None or final_fr < min_fr:
            min_fr = final_fr
            min_idx = idx
    v3.require(cur_h == Fraction(1), f"Incomplete coverage: ended at h={cur_h}, expected 1")
    return {
        "num_leaves": len(leaf_results),
        "bottleneck_idx": min_idx,
        "global_exact_fr": min_fr,
        "global_floor16": v3.frac_floor_decimal_str(min_fr, 16),
        "global_floor25": v3.frac_floor_decimal_str(min_fr, 25),
        "leaves": leaf_results,
    }


def run_v4_negative_controls(leaf: dict) -> int:
    # Run base v3 negative controls + 3 v4-specific adversarial controls
    base_res = v3.verify_leaf_pure_h(_strip_v4_keys(leaf), leaf_idx=0, check_claimed_lb=False)
    passed = 0
    if "v4_subadd" in leaf:
        # NC_v4_1: oversized x_j exceeding mu[n+j]
        c1 = copy.deepcopy(leaf)
        if c1["v4_subadd"]["x_lags"]:
            j0, x0 = c1["v4_subadd"]["x_lags"][0]
            c1["v4_subadd"]["x_lags"][0] = [j0, str(_to_exact_frac(x0, "x0") + Fraction(1, 100))]
            try:
                verify_v4_subadd_exact(c1, base_res, 0)
                raise RuntimeError("NC_v4_1 failed to reject oversized x_j!")
            except v3.VerificationError:
                passed += 1
        # NC_v4_2: negative theta
        c2 = copy.deepcopy(leaf)
        c2["v4_subadd"]["theta"] = "-1/1000000"
        try:
            verify_v4_subadd_exact(c2, base_res, 0)
            raise RuntimeError("NC_v4_2 failed to reject negative theta!")
        except v3.VerificationError:
            passed += 1
        # NC_v4_3: inflated claimed v4 bound
        c3 = copy.deepcopy(leaf)
        c3["cert_lb_v4_float64"] = float(leaf.get("cert_lb_v4_float64", 0.380635)) + 1e-7
        try:
            verify_v4_subadd_exact(c3, base_res, 0)
            raise RuntimeError("NC_v4_3 failed to reject inflated v4 bound!")
        except v3.VerificationError:
            passed += 1
    return passed


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("path", help="Path to global multi-leaf or single-leaf v4 JSON")
    ap.add_argument("--negative-controls", action="store_true")
    ap.add_argument("--no-claim-check", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    p = Path(args.path)
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))

    if "leaves" in data:
        res = verify_global_v4(data, check_claimed_lb=not args.no_claim_check)
        print(f"Mode              : GLOBAL MULTI-LEAF PURE-H v4 CERTIFICATE ({res['num_leaves']} leaves)")
        print(f"File              : {p.name} (SHA-256: {sha[:16]}...)")
        print(f"Coverage          : [0, 1] exact (zero gaps/overlaps)")
        print(f"Bottleneck leaf   : Leaf {res['bottleneck_idx']} ([{res['leaves'][res['bottleneck_idx']]['h_lo']}, {res['leaves'][res['bottleneck_idx']]['h_hi']}])")
        print(f"Strict 16-dec LB  : c* >= {res['global_floor16']}")
        print(f"Strict 25-dec LB  : c* >= {res['global_floor25']}")
        for lr in res["leaves"][:4]:
            print(
                f"  Leaf {lr['idx']:2d} [{lr['h_lo']:>7s}, {lr['h_hi']:>7s}] n={lr['n']:3d} "
                f"base={lr['cert_lb_floor16']} -> v4={lr['cert_v4_floor16']} (margin>={lr['rel_margin_floor7']})"
            )
        if args.negative_controls:
            nv4 = run_v4_negative_controls(data["leaves"][res["bottleneck_idx"]])
            print(f"v4 Negative ctrls : {nv4}/3 PASS")
    else:
        base_res = v3.verify_leaf_pure_h(data, leaf_idx=0, check_claimed_lb=not args.no_claim_check)
        final_fr = verify_v4_subadd_exact(data, base_res, 0)
        print(f"Mode              : SINGLE LEAF PURE-H v4 CERTIFICATE")
        print(f"File              : {p.name} (SHA-256: {sha[:16]}...)")
        print(f"Base 16-dec LB    : c* >= {base_res['cert_lb_floor16']}")
        print(f"v4   16-dec LB    : c* >= {v3.frac_floor_decimal_str(final_fr, 16)}")
        print(f"v4   25-dec LB    : c* >= {v3.frac_floor_decimal_str(final_fr, 25)}")
    print(f"Elapsed           : {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
