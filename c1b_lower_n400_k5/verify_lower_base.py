#!/usr/bin/env python3
"""
Standalone zero-float pure-Python exact-integer/Fraction verifier for the 17-leaf
Erdős Problem #36 (C_1b) global lower bound certificate (`c* >= 0.380626276855*`,
n = 400 Leaf 0 by J. P. Samar + Leaves 1..16 under CC-BY-4.0 from Sonny PR #430).

Zero third-party dependencies (Python 3 stdlib only). Safe under `python -O -I`.
Includes 3 planted negative controls (cover gap, non-PD matrix, inflated claim).
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_bundle_upstream as vb

PR430_LB_FLOOR16 = 0.3806234027168730


def _reject_cut_keys_in_base(cert: dict) -> None:
    leaves = cert.get("leaves")
    if isinstance(leaves, list):
        for idx, leaf in enumerate(leaves):
            if isinstance(leaf, dict):
                for key in leaf:
                    kl = str(key).lower()
                    if "cut" in kl:
                        raise vb.VerificationError(
                            f"Leaf {idx}: unexpected cut key {key!r} in base exact_u_n3 certificate"
                        )


def verify_global_base(cert: dict, check_claimed_lb: bool = True) -> dict:
    _reject_cut_keys_in_base(cert)
    if isinstance(cert, dict):
        leaves = cert.get("leaves")
        if isinstance(leaves, list) and "num_leaves" in cert:
            nl = vb.require_strict_int(cert["num_leaves"], "cert.num_leaves")
            vb.require(nl == len(leaves), f"Certificate num_leaves={nl} != len(leaves)={len(leaves)}")
    return vb.verify_global_certificate(cert, check_claimed_lb=check_claimed_lb, exact_stdlib=True)


def run_negative_controls(cert: dict) -> None:
    # NC1: Gap in [0, 1] cover must fail
    c1 = copy.deepcopy(cert)
    c1["leaves"][1]["h_lo"] = "0.002"
    try:
        verify_global_base(c1)
        raise RuntimeError("NC1 (cover gap) failed to reject!")
    except vb.VerificationError:
        pass

    # NC2: Inflated bound above exact rational floor must fail
    c2 = copy.deepcopy(cert)
    c2["leaves"][0]["cert_lb_arb_lower"] = 0.380626300000
    try:
        verify_global_base(c2)
        raise RuntimeError("NC2 (inflated bound) failed to reject!")
    except vb.VerificationError:
        pass

    # NC3: Tampered non-PD Leaf 0 (negative lambda shift) must fail
    c3 = copy.deepcopy(cert)
    c3["leaves"][0]["lam"][0] = -1.0
    try:
        verify_global_base(c3)
        raise RuntimeError("NC3 (negative lambda / non-PD) failed to reject!")
    except vb.VerificationError:
        pass

    # NC4: num_leaves mismatch must fail
    c4 = copy.deepcopy(cert)
    c4["num_leaves"] = len(c4["leaves"]) + 1
    try:
        verify_global_base(c4, check_claimed_lb=False)
        raise RuntimeError("NC4 (num_leaves mismatch) failed to reject!")
    except vb.VerificationError:
        pass

    # NC5: Unexpected cut-like key in base leaf must fail
    c5 = copy.deepcopy(cert)
    c5["leaves"][0]["wb_k5_cuts_fake"] = []
    try:
        verify_global_base(c5, check_claimed_lb=False)
        raise RuntimeError("NC5 (unexpected cut key in base leaf) failed to reject!")
    except vb.VerificationError:
        pass
    print(
        "Negative controls: ALL 5 PASSED "
        "(rejected cover gap, inflated bound, non-PD tampering, num_leaves mismatch, and cut-key tampering)."
    )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cert_path", nargs="?", default="cert_global_1d_bessel_n400.json")
    ap.add_argument("--negative-controls", action="store_true")
    ap.add_argument("--no-claim-check", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    p = Path(args.cert_path)
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))

    res = verify_global_base(cert, check_claimed_lb=not args.no_claim_check)
    lim = res["limiter"]
    print(f"File              : {p.name}")
    print(f"SHA-256           : {sha}")
    print(f"Leaves verified   : {res['num_leaves']}/17 (gap-free [0, 1] cover, exact Fraction)")
    print(f"Limiter leaf      : Leaf {lim['idx']} (n={lim['n']}, [{lim['h_lo']}, {lim['h_hi']}])")
    print(f"PD proof method   : {lim['pd_method']} (min_gersh={lim['min_gersh_floor7']}, min_chol={lim['min_chol_floor7']})")
    print(f"Strict 12-dec LB  : c* >= {res['global_lb_floor12']}")
    print(f"Strict 16-dec LB  : c* >= {res['global_lb_floor16']}")
    print(f"vs PR #430        : +{res['global_lb'] - PR430_LB_FLOOR16:.6e} (strictly higher: {res['global_lb'] > PR430_LB_FLOOR16})")
    print(f"Outer [0.006, 1]  : >= {res['outer_0006_floor16']}")
    print(f"Elapsed           : {time.time() - t0:.2f}s")

    if args.negative_controls:
        run_negative_controls(cert)


if __name__ == "__main__":
    main()
