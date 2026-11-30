#!/usr/bin/env python3
"""
Unified Auto-Dispatching Zero-Float Pure-Python Lower Bound Verifier for Erdős #36 (C_1b).

Supports all certificate formats:
  1. Global 17-leaf base (`exact_u_n3` without cuts) -> `verify_lower_base`
  2. Global / single-leaf metric-triangle or modular-cut certificates -> `verify_lower_tri` / `verify_lower_c1_rlt_tri`
  3. Single-leaf Idea-4 / modular-cut certificates -> `verify_lower_c1_rlt_tri`
  4. Global 21+ leaf Idea-4 certificates (c1 subleaves + outer h-leaves) -> `verify_global_c1_rlt_tri`

Zero third-party dependencies (Python 3 stdlib only), zero assert statements,
safe under `python -O -I` from any working directory.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_bundle_upstream as vb
import verify_global_c1_rlt_tri as vg
import verify_lower_base as vbase
import verify_lower_c1_rlt_tri as v4
import verify_lower_tri as vt

VerificationError = vb.VerificationError
require = vb.require


def verify_any_certificate(data: dict, check_claimed_lb: bool = True) -> tuple[str, dict]:
    require(isinstance(data, dict), "Certificate root must be a JSON object")

    if "leaves" not in data:
        v4.reject_unknown_cut_keys(data, 0)
        require(("c1_lo" in data) == ("c1_hi" in data), "Leaf 0: partial c1_lo/c1_hi specification")
        form = data.get("formulation")
        has_extra_cuts = any(k in data for k in (v4.SUPPORTED_CUT_KEYS - {"tri_cuts"}))
        if (
            form == "exact_u_random_offset_1d_bessel_c1_rlt_triangle"
            or "c1_lo" in data
            or has_extra_cuts
            or form in ("exact_u_random_offset_1d_bessel_cuts", "exact_u_random_offset_1d_bessel_wrapped_v2")
        ):
            return "single_c1_cuts", v4.verify_leaf_c1_rlt_tri(data, 0, check_claimed_lb=check_claimed_lb)
        if "tri_cuts" in data or form == "exact_u_random_offset_1d_bessel_metric_triangle":
            return "single_tri", vt.verify_leaf_exact_stdlib_tri(data, 0, check_claimed_lb=check_claimed_lb)
        return "single_base", vb.verify_leaf_exact_stdlib(data, 0, check_claimed_lb=check_claimed_lb)

    leaves = data.get("leaves")
    require(isinstance(leaves, list) and len(leaves) >= 1, "Certificate missing non-empty leaves list")
    if "num_leaves" in data:
        nl = vb.require_strict_int(data["num_leaves"], "cert.num_leaves")
        require(nl == len(leaves), f"Certificate num_leaves={nl} != len(leaves)={len(leaves)}")
    for idx, lf in enumerate(leaves):
        require(isinstance(lf, dict), f"Leaf {idx} is not a JSON object")
        v4.reject_unknown_cut_keys(lf, idx)
        require(("c1_lo" in lf) == ("c1_hi" in lf), f"Leaf {idx}: partial c1_lo/c1_hi specification")

    has_c1 = any(
        lf.get("formulation") == "exact_u_random_offset_1d_bessel_c1_rlt_triangle"
        or ("c1_lo" in lf and "c1_hi" in lf)
        for lf in leaves
    )
    if has_c1:
        return "global_c1", vg.verify_global_21leaf(data, check_claimed_lb=check_claimed_lb)

    has_cuts_or_tri = any(
        lf.get("formulation")
        in (
            "exact_u_random_offset_1d_bessel_metric_triangle",
            "exact_u_random_offset_1d_bessel_cuts",
            "exact_u_random_offset_1d_bessel_wrapped_v2",
        )
        or any(k in lf for k in v4.SUPPORTED_CUT_KEYS)
        for lf in leaves
    )
    if has_cuts_or_tri:
        return "global_tri", vt.verify_global_certificate_tri(data, check_claimed_lb=check_claimed_lb)

    return "global_base", vbase.verify_global_base(data, check_claimed_lb=check_claimed_lb)


def main() -> None:
    ap = argparse.ArgumentParser(description="Unified zero-float Erdős #36 LB certificate verifier")
    ap.add_argument("path", help="Path to single-leaf or global LB certificate JSON")
    ap.add_argument("--negative-controls", action="store_true")
    ap.add_argument("--no-claim-check", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    p = Path(args.path)
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    check_claim = not args.no_claim_check

    mode, res = verify_any_certificate(data, check_claimed_lb=check_claim)

    if mode == "global_c1":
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
            vg.run_negative_controls_global(data, lim["idx"])

    elif mode == "global_tri":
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
            vt.run_negative_controls_global(data)

    elif mode == "global_base":
        lim = res["limiter"]
        print(f"File              : {p.name}")
        print(f"SHA-256           : {sha}")
        print(f"Leaves verified   : {res['num_leaves']}/17 (gap-free [0, 1] cover, exact Fraction)")
        print(f"Limiter leaf      : Leaf {lim['idx']} (n={lim['n']}, [{lim['h_lo']}, {lim['h_hi']}])")
        print(f"PD proof method   : {lim['pd_method']} (min_gersh={lim['min_gersh_floor7']}, min_chol={lim['min_chol_floor7']})")
        print(f"Strict 12-dec LB  : c* >= {res['global_lb_floor12']}")
        print(f"Strict 16-dec LB  : c* >= {res['global_lb_floor16']}")
        print(f"vs PR #430        : +{res['global_lb'] - vbase.PR430_LB_FLOOR16:.6e} (strictly higher: {res['global_lb'] > vbase.PR430_LB_FLOOR16})")
        print(f"Outer [0.006, 1]  : >= {res['outer_0006_floor16']}")
        print(f"Elapsed           : {time.time() - t0:.2f}s")
        if args.negative_controls:
            vbase.run_negative_controls(data)

    else:
        print(f"Mode              : SINGLE LEAF CERTIFICATE ({mode})")
        print(f"File              : {p.name} (SHA-256: {sha[:16]}...)")
        print(
            f"Grid & Cuts       : n={res['n']}, rlt={res.get('num_rlt_cuts', 0)}, tri={res.get('num_tri_cuts', 0)}, "
            f"wb_tri={res.get('num_wb_tri_cuts', 0)}, wb_rlt={res.get('num_wb_rlt_cuts', 0)}, "
            f"bnd_rlt={res.get('num_boundary_rlt_cuts', 0)}, k5={res.get('num_k5_cuts', 0)}, "
            f"wb_k5={res.get('num_wb_k5_cuts', 0)}, [{res['h_lo']}, {res['h_hi']}]"
        )
        print(f"PD proof method   : {res['pd_method']} (rel_margin >= {res.get('rel_margin_floor7', res.get('min_gersh_floor7', '0.0000000'))})")
        print(f"Strict 12-dec LB  : c* >= {res['cert_lb_floor12']}")
        print(f"Strict 16-dec LB  : c* >= {res['cert_lb_floor16']}")
        print(f"Elapsed           : {time.time() - t0:.2f}s")
        if args.negative_controls:
            v4.run_negative_controls_c1_rlt_tri(data)


if __name__ == "__main__":
    main()
