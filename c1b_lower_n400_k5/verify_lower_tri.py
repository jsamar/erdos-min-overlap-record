#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Python Exact-Integer/Fraction Verifier for Erdős #36 (C_1b)
Lower Bound Certificates with 3-Point Metric Triangle Cuts (`tri_cuts`) and Modular Cuts.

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

VerificationError = vb.VerificationError
require = vb.require
require_finite_float = vb.require_finite_float
require_strict_int = vb.require_strict_int
parse_rational_strict = vb.parse_rational_strict


def parse_and_validate_tri_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[int, int, int, int, int, int, Fraction]]:
    return v4.parse_and_validate_tri_cuts(leaf, leaf_idx, n)


def verify_leaf_exact_stdlib_tri(
    leaf: dict,
    leaf_idx: int = 0,
    check_claimed_lb: bool = True,
    pi_bounds: tuple[Fraction, Fraction] | None = None,
) -> dict:
    """Verify one 1D Bessel + tri_cuts (and optional modular cuts) leaf in pure Python stdlib exact arithmetic."""
    require(isinstance(leaf, dict), f"Leaf {leaf_idx} is not a JSON object")
    orig_form = leaf.get("formulation")
    require(
        orig_form
        in (
            "exact_u_n3",
            "exact_u_random_offset_1d_bessel_metric_triangle",
            "exact_u_random_offset_1d_bessel_cuts",
            "exact_u_random_offset_1d_bessel_wrapped_v2",
        ),
        f"Leaf {leaf_idx}: unexpected formulation {orig_form!r}",
    )
    res = v4.verify_leaf_c1_rlt_tri(
        leaf,
        leaf_idx=leaf_idx,
        check_claimed_lb=check_claimed_lb,
        pi_bounds=pi_bounds,
        warn_c1=False,
    )
    res["h_lo"] = str(leaf.get("h_lo", res["h_lo"]))
    res["h_hi"] = str(leaf.get("h_hi", res["h_hi"]))
    return res


def verify_global_certificate_tri(cert_data: dict, check_claimed_lb: bool = True) -> dict:
    require(isinstance(cert_data, dict), "Certificate root is not a JSON object")
    bcn = require_strict_int(cert_data.get("bessel_const_num"), "cert.bessel_const_num")
    require(bcn == 4, f"Wrong global bessel_const_num {bcn}")
    leaves = cert_data.get("leaves")
    require(isinstance(leaves, list) and len(leaves) >= 1, "Certificate missing non-empty leaves list")
    if "num_leaves" in cert_data:
        nl = require_strict_int(cert_data["num_leaves"], "cert.num_leaves")
        require(nl == len(leaves), f"Certificate num_leaves={nl} != len(leaves)={len(leaves)}")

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
    gfr = limiter["cert_exact_fr"]
    if check_claimed_lb and "global_certified_lb" in cert_data:
        claimed_g = require_finite_float(cert_data["global_certified_lb"], "global_certified_lb")
        require(
            gfr >= Fraction(claimed_g),
            f"Claimed global_certified_lb {claimed_g:.16f} exceeds exact rational minimum {vb.frac_floor_decimal_str(gfr, 16)}",
        )

    return {
        "num_leaves": len(results),
        "limiter": limiter,
        "global_lb": limiter["cert_lb"],
        "global_lb_floor12": limiter["cert_lb_floor12"],
        "global_lb_floor16": limiter["cert_lb_floor16"],
        "global_exact_fr": gfr,
        "results": results,
    }


def run_negative_controls_leaf(leaf: dict) -> int:
    return v4.run_negative_controls_c1_rlt_tri(leaf)


def run_negative_controls_global(cert: dict) -> int:
    c_gap = copy.deepcopy(cert)
    if len(c_gap["leaves"]) >= 2:
        c_gap["leaves"][0]["h_hi"] = "0.0005"
        c_gap["leaves"][1]["h_lo"] = "0.002"
    else:
        c_gap["leaves"][0]["h_hi"] = "0.5"
    try:
        verify_global_certificate_tri(c_gap, check_claimed_lb=False)
        raise RuntimeError("Global cover-gap negative control failed to reject!")
    except VerificationError:
        pass

    c_nl = copy.deepcopy(cert)
    c_nl["num_leaves"] = len(c_nl["leaves"]) + 1
    try:
        verify_global_certificate_tri(c_nl, check_claimed_lb=False)
        raise RuntimeError("NC_NUM_LEAVES_MISMATCH failed to reject!")
    except VerificationError:
        pass

    cnt = run_negative_controls_leaf(cert["leaves"][0])
    print("Global cover-gap & num_leaves-mismatch negative controls: ALL 2 PASSED.")
    return cnt + 2


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("path", help="Path to either a single leaf JSON or a global certificate JSON")
    ap.add_argument("--negative-controls", action="store_true")
    ap.add_argument("--no-claim-check", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    p = Path(args.path)
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    check_claim = not args.no_claim_check

    if "leaves" in data:
        res = verify_global_certificate_tri(data, check_claimed_lb=check_claim)
        lim = res["limiter"]
        print(f"Mode              : GLOBAL {res['num_leaves']}-LEAF CERTIFICATE")
        print(f"File              : {p.name} (SHA-256: {sha[:16]}...)")
        print(f"Leaves verified   : {res['num_leaves']} (gap-free [0, 1] cover, exact Fraction)")
        print(f"Limiter leaf      : Leaf {lim['idx']} (n={lim['n']}, tri_cuts={lim['num_tri_cuts']}, wb_k5={lim.get('num_wb_k5_cuts', 0)}, [{lim['h_lo']}, {lim['h_hi']}])")
        print(f"PD proof method   : {lim['pd_method']} (rel_margin >= {lim['rel_margin_floor7']})")
        print(f"Strict 12-dec LB  : c* >= {res['global_lb_floor12']}")
        print(f"Strict 16-dec LB  : c* >= {res['global_lb_floor16']}")
        print(f"Elapsed           : {time.time() - t0:.2f}s")
        if args.negative_controls:
            run_negative_controls_global(data)
    else:
        res = verify_leaf_exact_stdlib_tri(data, leaf_idx=0, check_claimed_lb=check_claim)
        print(f"Mode              : SINGLE LEAF CERTIFICATE")
        print(f"File              : {p.name} (SHA-256: {sha[:16]}...)")
        print(f"Grid & Cuts       : n={res['n']}, tri_cuts={res['num_tri_cuts']}, wb_k5={res.get('num_wb_k5_cuts', 0)}, [{res['h_lo']}, {res['h_hi']}]")
        print(f"PD proof method   : {res['pd_method']} (rel_margin >= {lim_rel if (lim_rel := res['rel_margin_floor7']) else '0'})")
        print(f"Strict 12-dec LB  : c* >= {res['cert_lb_floor12']}")
        print(f"Strict 16-dec LB  : c* >= {res['cert_lb_floor16']}")
        print(f"Elapsed           : {time.time() - t0:.2f}s")
        if args.negative_controls:
            run_negative_controls_leaf(data)


if __name__ == "__main__":
    main()
