#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Python Global Verifier for 21-Leaf Erdős #36 (C_1b)
Certificates with WLOG c1 >= 0 + Pairwise RLT + 3-Point Metric Triangles!

Verifies:
  1. 5 Leaf-0 subleaves (h in [0, 0.0015]) form a gap-free exact rational cover of
     c1 in [0, c1_top] where c1_top >= 2 / pi_lo (certifying the full WLOG range [0, 2/pi]
     since complement-reflection CR: u(x) -> -u(-x) preserves m1 and flips c1 -> -c1,
     and |c1(f)| = |0.5 * int_{-1}^1 cos(pi*x) u(x) dx| <= 0.5 * int_{-1}^1 |cos(pi*x)| dx = 2/pi).
  2. 16 outer leaves (from Sonny PR #430, CC-BY-4.0) form a gap-free exact rational cover
     of h in [0.0015, 1].
  3. Every leaf passes 100% zero-float exact-integer PD verification + exact Fraction corner bounds.
  4. 7 planted negative controls on the global limiter leaf.
"""
from __future__ import annotations

import argparse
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
if str(UPSTREAM_DIR) not in sys.path:
    sys.path.insert(0, str(UPSTREAM_DIR))

import verify_bundle_upstream as vb
import verify_lower_c1_rlt_tri as v4

require = vb.require
VerificationError = vb.VerificationError


def verify_global_21leaf(cert_data: dict, check_claimed_lb: bool = True) -> dict:
    require(isinstance(cert_data, dict), "Certificate root must be a JSON object")
    bcn = vb.require_strict_int(cert_data.get("bessel_const_num"), "cert.bessel_const_num")
    require(bcn == 4, f"Wrong global bessel_const_num {bcn}")
    leaves = cert_data.get("leaves")
    require(isinstance(leaves, list) and len(leaves) >= 2, "Certificate missing leaves list")

    pi_lo, pi_hi = vb.compute_certified_pi_bounds()
    c1_max_needed = Fraction(2, 1) / pi_lo  # strict upper bound on 2/pi = 0.63661977...

    leaf0_sub = []
    outer_leaves = []
    all_results = []
    for idx, leaf in enumerate(leaves):
        form = leaf.get("formulation")
        if form == "exact_u_random_offset_1d_bessel_c1_rlt_triangle":
            res = v4.verify_leaf_c1_rlt_tri(leaf, leaf_idx=idx, check_claimed_lb=check_claimed_lb, pi_bounds=(pi_lo, pi_hi))
            res["h_lo_fr"] = vb.parse_rational_strict(leaf["h_lo"], f"leaf[{idx}].h_lo")
            res["h_hi_fr"] = vb.parse_rational_strict(leaf["h_hi"], f"leaf[{idx}].h_hi")
            res["c1_lo_fr"] = vb.parse_rational_strict(leaf["c1_lo"], f"leaf[{idx}].c1_lo")
            res["c1_hi_fr"] = vb.parse_rational_strict(leaf["c1_hi"], f"leaf[{idx}].c1_hi")
            leaf0_sub.append(res)
            all_results.append(res)
        elif form == "exact_u_n3":
            res = vb.verify_leaf_exact_stdlib(leaf, leaf_idx=idx, check_claimed_lb=check_claimed_lb, pi_bounds=(pi_lo, pi_hi))
            outer_leaves.append(res)
            all_results.append(res)
        else:
            raise VerificationError(f"Leaf {idx}: unexpected formulation {form!r}")

    # 1. Verify Leaf-0 c1 subleaves all cover [0, h_split] and gap-free cover c1 in [0, >= 2/pi_lo]
    require(len(leaf0_sub) >= 1, "No Leaf-0 c1 subleaves found")
    h_split = leaf0_sub[0]["h_hi_fr"]
    for r in leaf0_sub:
        require(r["h_lo_fr"] == Fraction(0) and r["h_hi_fr"] == h_split, f"Leaf {r['idx']}: inconsistent Leaf-0 h-range [{r['h_lo_fr']}, {r['h_hi_fr']}]")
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
    return {
        "num_leaves": len(all_results),
        "num_c1_subleaves": len(leaf0_sub),
        "num_outer_leaves": len(outer_leaves),
        "c1_cover_hi": str(cur_c1),
        "limiter": limiter,
        "global_lb": limiter["cert_lb"],
        "global_lb_floor12": limiter["cert_lb_floor12"],
        "global_lb_floor16": limiter["cert_lb_floor16"],
        "results": all_results,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("path")
    ap.add_argument("--negative-controls", action="store_true")
    args = ap.parse_args()
    t0 = time.time()
    p = Path(args.path)
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    res = verify_global_21leaf(data, check_claimed_lb=True)
    lim = res["limiter"]
    print(f"Mode              : GLOBAL {res['num_leaves']}-LEAF CERTIFICATE ({res['num_c1_subleaves']} c1-subleaves + {res['num_outer_leaves']} outer h-leaves)")
    print(f"File              : {p.name} (SHA-256: {sha[:16]}...)")
    print(f"Cover verified    : gap-free [0, 0.0015] x [0, {res['c1_cover_hi']}] (>= 2/pi) U [0.0015, 1] in exact Fraction")
    print(f"Limiter leaf      : Leaf {lim['idx']} (n={lim['n']}, rlt={lim.get('num_rlt_cuts',0)}, tri={lim.get('num_tri_cuts',0)}, c1=[{lim.get('c1_lo','all')},{lim.get('c1_hi','all')}])")
    print(f"PD proof method   : {lim['pd_method']} (rel_margin >= {lim['rel_margin_floor7']})")
    print(f"Strict 12-dec LB  : c* >= {res['global_lb_floor12']}")
    print(f"Strict 16-dec LB  : c* >= {res['global_lb_floor16']}")
    print(f"Elapsed           : {time.time() - t0:.2f}s")
    if args.negative_controls:
        v4.run_negative_controls_c1_rlt_tri(data["leaves"][lim["idx"]])


if __name__ == "__main__":
    main()
