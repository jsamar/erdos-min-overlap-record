#!/usr/bin/env python3
"""
Standalone zero-float pure-Python exact-integer/Fraction verifier for the 17-leaf
Erdős Problem #36 (C_1b) global lower bound certificate (`c* >= 0.380624959170*`,
n = 280 Leaf 0 by J. P. Samar + Leaves 1..16 under CC-BY-4.0 from Sonny PR #430).

Zero third-party dependencies (Python 3 stdlib only). Runs in ~1-2 seconds.
Includes 3 planted negative controls (cover gap, non-PD matrix, inflated claim).
"""
import argparse
import copy
import hashlib
import json
import time
from pathlib import Path
import verify_bundle_upstream as vb

PR430_LB_FLOOR16 = 0.3806234027168730


def run_negative_controls(cert: dict):
    # NC1: Gap in [0, 1] cover must fail
    c1 = copy.deepcopy(cert)
    c1["leaves"][1]["h_lo"] = "0.002"
    try:
        vb.verify_global_certificate(c1, exact_stdlib=True)
        raise AssertionError("NC1 (cover gap) failed to reject!")
    except vb.VerificationError:
        pass

    # NC2: Inflated bound above exact rational floor must fail
    c2 = copy.deepcopy(cert)
    c2["leaves"][0]["cert_lb_arb_lower"] = 0.380625000000
    try:
        vb.verify_global_certificate(c2, exact_stdlib=True)
        raise AssertionError("NC2 (inflated bound) failed to reject!")
    except vb.VerificationError:
        pass

    # NC3: Tampered non-PD Leaf 0 (negative lambda shift) must fail
    c3 = copy.deepcopy(cert)
    c3["leaves"][0]["lam"][0] = -1.0
    try:
        vb.verify_global_certificate(c3, exact_stdlib=True)
        raise AssertionError("NC3 (negative lambda / non-PD) failed to reject!")
    except vb.VerificationError:
        pass
    print("Negative controls: ALL 3 PASSED (rejected cover gap, inflated bound, and non-PD tampering).")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert_path", nargs="?", default="cert_global_1d_bessel_n280.json")
    ap.add_argument("--negative-controls", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    p = Path(args.cert_path)
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))

    res = vb.verify_global_certificate(cert, exact_stdlib=True)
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
