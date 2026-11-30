#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Python Global Verifier for Multi-Leaf Erdős #36 (C_1b)
Certificates with c1 Subleaves + Outer h-Leaves and Modular Cutting Planes.

Verifies:
  1. Leaf-0 c1 subleaves (on [0, h_split]) form a gap-free exact rational cover of
     c1 in [0, c1_top] where c1_top >= 2 / pi_lo (full WLOG range [0, 2/pi] via
     complement-reflection symmetry).
  2. Outer leaves form a gap-free exact rational cover of h in [h_split, 1],
     supporting `exact_u_n3`, `exact_u_random_offset_1d_bessel_metric_triangle`,
     `exact_u_random_offset_1d_bessel_cuts`, and
     `exact_u_random_offset_1d_bessel_wrapped_v2` formulations.
  3. Every leaf passes 100% zero-float exact-integer PD verification + exact Fraction bounds.
  4. Optional `global_certified_lb` check against exact rational minimum.
  5. Planted negative controls on the global limiter leaf and global cover.

Zero third-party dependencies (Python 3 stdlib only), zero assert statements,
safe under `python -O -I` from any working directory.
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

HERE = Path(__file__).resolve().parent
UPSTREAM_DIR = HERE
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_bundle_upstream as vb
import verify_lower_c1_rlt_tri as v4

require = vb.require
VerificationError = vb.VerificationError


def _has_any_cut_key(leaf: dict) -> bool:
    return any(k in v4.SUPPORTED_CUT_KEYS for k in leaf)


def verify_global_21leaf(cert_data: dict, check_claimed_lb: bool = True, warn_c1: bool = True) -> dict:
    require(isinstance(cert_data, dict), "Certificate root must be a JSON object")
    bcn = vb.require_strict_int(cert_data.get("bessel_const_num"), "cert.bessel_const_num")
    require(bcn == 4, f"Wrong global bessel_const_num {bcn}")
    leaves = cert_data.get("leaves")
    require(isinstance(leaves, list) and len(leaves) >= 2, "Certificate missing leaves list (expected >= 2 leaves)")
    if "num_leaves" in cert_data:
        nl = vb.require_strict_int(cert_data["num_leaves"], "cert.num_leaves")
        require(nl == len(leaves), f"Certificate num_leaves={nl} != len(leaves)={len(leaves)}")

    pi_lo, pi_hi = vb.compute_certified_pi_bounds()
    c1_max_needed = Fraction(2, 1) / pi_lo

    leaf0_sub = []
    outer_leaves = []
    all_results = []
    for idx, leaf in enumerate(leaves):
        require(isinstance(leaf, dict), f"Leaf {idx} is not a JSON object")
        v4.reject_unknown_cut_keys(leaf, idx)
        require(("c1_lo" in leaf) == ("c1_hi" in leaf), f"Leaf {idx}: partial c1_lo/c1_hi specification")
        form = leaf.get("formulation")
        is_c1_sub = (form == "exact_u_random_offset_1d_bessel_c1_rlt_triangle") or (
            form in ("exact_u_random_offset_1d_bessel_cuts", "exact_u_random_offset_1d_bessel_wrapped_v2")
            and "c1_lo" in leaf
            and "c1_hi" in leaf
        )
        if is_c1_sub:
            res = v4.verify_leaf_c1_rlt_tri(
                leaf,
                leaf_idx=idx,
                check_claimed_lb=check_claimed_lb,
                pi_bounds=(pi_lo, pi_hi),
                warn_c1=warn_c1,
            )
            leaf0_sub.append(res)
            all_results.append(res)
        elif form == "exact_u_n3" and not _has_any_cut_key(leaf):
            res = vb.verify_leaf_exact_stdlib(
                leaf,
                leaf_idx=idx,
                check_claimed_lb=check_claimed_lb,
                pi_bounds=(pi_lo, pi_hi),
            )
            res["rel_margin_floor7"] = res.get("min_gersh_floor7", "0.0000000")
            outer_leaves.append(res)
            all_results.append(res)
        elif form in (
            "exact_u_n3",
            "exact_u_random_offset_1d_bessel_metric_triangle",
            "exact_u_random_offset_1d_bessel_cuts",
            "exact_u_random_offset_1d_bessel_wrapped_v2",
        ):
            res = v4.verify_leaf_c1_rlt_tri(
                leaf,
                leaf_idx=idx,
                check_claimed_lb=check_claimed_lb,
                pi_bounds=(pi_lo, pi_hi),
                warn_c1=False,
            )
            outer_leaves.append(res)
            all_results.append(res)
        else:
            raise VerificationError(f"Leaf {idx}: unexpected formulation {form!r}")

    # 1. Verify Leaf-0 c1 subleaves all cover [0, h_split] and gap-free cover c1 in [0, >= 2/pi_lo]
    require(len(leaf0_sub) >= 1, "No Leaf-0 c1 subleaves found")
    require(len(outer_leaves) >= 1, "No outer h-leaves found")
    h_split = leaf0_sub[0]["h_hi_fr"]
    h_split_str = str(leaves[leaf0_sub[0]["idx"]].get("h_hi", h_split))
    for r in leaf0_sub:
        require(
            r["h_lo_fr"] == Fraction(0) and r["h_hi_fr"] == h_split,
            f"Leaf {r['idx']}: inconsistent Leaf-0 h-range [{r['h_lo_fr']}, {r['h_hi_fr']}] (expected [0, {h_split}])",
        )
    ord_c1 = sorted(leaf0_sub, key=lambda r: (r["c1_lo_fr"], r["c1_hi_fr"]))
    require(ord_c1[0]["c1_lo_fr"] == Fraction(0), f"c1 cover does not start at 0 (starts at {ord_c1[0]['c1_lo_fr']})")
    cur_c1 = ord_c1[0]["c1_hi_fr"]
    for r in ord_c1[1:]:
        require(r["c1_lo_fr"] <= cur_c1, f"c1 cover gap between {cur_c1} and {r['c1_lo_fr']}")
        if r["c1_hi_fr"] > cur_c1:
            cur_c1 = r["c1_hi_fr"]
    require(cur_c1 >= c1_max_needed, f"c1 cover ends at {cur_c1} < 2/pi_lo ({float(c1_max_needed):.12f})")

    # 2. Verify outer leaves gap-free cover [h_split, 1]
    ord_h = sorted(outer_leaves, key=lambda r: (r["h_lo_fr"], r["h_hi_fr"]))
    require(ord_h[0]["h_lo_fr"] <= h_split, f"h cover gap between {h_split} and {ord_h[0]['h_lo_fr']}")
    cur_h = h_split
    for r in ord_h:
        require(r["h_lo_fr"] <= cur_h, f"h cover gap between {cur_h} and {r['h_lo_fr']}")
        if r["h_hi_fr"] > cur_h:
            cur_h = r["h_hi_fr"]
    require(cur_h == Fraction(1), f"h cover does not reach 1 (ends at {cur_h})")

    limiter = min(all_results, key=lambda r: r["cert_exact_fr"])
    gfr = limiter["cert_exact_fr"]
    if check_claimed_lb and "global_certified_lb" in cert_data:
        claimed_g = vb.require_finite_float(cert_data["global_certified_lb"], "global_certified_lb")
        require(
            gfr >= Fraction(claimed_g),
            f"Claimed global_certified_lb {claimed_g:.16f} exceeds exact rational minimum {vb.frac_floor_decimal_str(gfr, 16)}",
        )

    return {
        "num_leaves": len(all_results),
        "num_c1_subleaves": len(leaf0_sub),
        "num_outer_leaves": len(outer_leaves),
        "h_split": h_split_str,
        "h_split_fr": h_split,
        "c1_cover_hi": str(cur_c1),
        "limiter": limiter,
        "global_lb": limiter["cert_lb"],
        "global_lb_floor12": limiter["cert_lb_floor12"],
        "global_lb_floor16": limiter["cert_lb_floor16"],
        "global_exact_fr": gfr,
        "results": all_results,
    }


def run_negative_controls_global(cert_data: dict, lim_idx: int) -> None:
    # 1. Global c1-cover gap check
    c_c1_gap = copy.deepcopy(cert_data)
    first_c1_idx = next(
        i for i, lf in enumerate(c_c1_gap["leaves"])
        if lf.get("formulation") == "exact_u_random_offset_1d_bessel_c1_rlt_triangle" or ("c1_lo" in lf and "c1_hi" in lf)
    )
    c_c1_gap["leaves"][first_c1_idx]["c1_hi"] = "0.001"
    try:
        verify_global_21leaf(c_c1_gap, check_claimed_lb=False, warn_c1=False)
        raise RuntimeError("Global c1-cover gap negative control failed to reject!")
    except VerificationError:
        pass

    # 2. Global outer h-cover gap check
    c_h_gap = copy.deepcopy(cert_data)
    first_outer_idx = next(
        i for i, lf in enumerate(c_h_gap["leaves"])
        if not (lf.get("formulation") == "exact_u_random_offset_1d_bessel_c1_rlt_triangle" or ("c1_lo" in lf and "c1_hi" in lf))
    )
    c_h_gap["leaves"][first_outer_idx]["h_lo"] = "0.99"
    try:
        verify_global_21leaf(c_h_gap, check_claimed_lb=False, warn_c1=False)
        raise RuntimeError("Global outer h-cover gap negative control failed to reject!")
    except VerificationError:
        pass

    # 3. Global num_leaves mismatch check
    c_nl = copy.deepcopy(cert_data)
    c_nl["num_leaves"] = len(c_nl["leaves"]) + 1
    try:
        verify_global_21leaf(c_nl, check_claimed_lb=False, warn_c1=False)
        raise RuntimeError("NC_NUM_LEAVES_MISMATCH failed to reject!")
    except VerificationError:
        pass

    # 4. Full leaf & cut adversarial suite on the global limiter leaf
    v4.run_negative_controls_c1_rlt_tri(cert_data["leaves"][lim_idx])
    print("Global cover-gap & num_leaves-mismatch negative controls (c1-gap, outer-h-gap, num_leaves-mismatch): ALL 3 PASSED.")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("path")
    ap.add_argument("--negative-controls", action="store_true")
    ap.add_argument("--no-claim-check", action="store_true")
    args = ap.parse_args()
    t0 = time.time()
    p = Path(args.path)
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    res = verify_global_21leaf(data, check_claimed_lb=not args.no_claim_check)
    lim = res["limiter"]
    print(f"Mode              : GLOBAL {res['num_leaves']}-LEAF CERTIFICATE ({res['num_c1_subleaves']} c1-subleaves + {res['num_outer_leaves']} outer h-leaves)")
    print(f"File              : {p.name} (SHA-256: {sha[:16]}...)")
    print(f"Cover verified    : gap-free [0, {res['h_split']}] x [0, {res['c1_cover_hi']}] (>= 2/pi) U [{res['h_split']}, 1] in exact Fraction")
    print(
        f"Limiter leaf      : Leaf {lim['idx']} (n={lim['n']}, rlt={lim.get('num_rlt_cuts', 0)}, "
        f"tri={lim.get('num_tri_cuts', 0)}, wb_tri={lim.get('num_wb_tri_cuts', 0)}, "
        f"wb_rlt={lim.get('num_wb_rlt_cuts', 0)}, bnd_rlt={lim.get('num_boundary_rlt_cuts', 0)}, "
        f"k5={lim.get('num_k5_cuts', 0)}, wb_k5={lim.get('num_wb_k5_cuts', 0)}, "
        f"c1=[{lim.get('c1_lo', 'all')},{lim.get('c1_hi', 'all')}])"
    )
    print(f"PD proof method   : {lim['pd_method']} (rel_margin >= {lim.get('rel_margin_floor7', lim.get('min_gersh_floor7', '0.0000000'))})")
    print(f"Strict 12-dec LB  : c* >= {res['global_lb_floor12']}")
    print(f"Strict 16-dec LB  : c* >= {res['global_lb_floor16']}")
    print(f"Elapsed           : {time.time() - t0:.2f}s")
    if args.negative_controls:
        run_negative_controls_global(data, lim["idx"])


if __name__ == "__main__":
    main()
