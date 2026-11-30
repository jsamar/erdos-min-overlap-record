#!/usr/bin/env python3
"""
Fast pure-stdlib unit tests for `erdos_problem_thirty_six/verify/`.
Covers:
  1. AST zero-assert check on every .py file in `verify/`.
  2. UB `verify.py` strict integer parsing, N cross-check, and negative controls.
  3. Exact rational/integer cut arithmetic (`rlt_cuts`, `tri_cuts`, `wb_tri_cuts`,
     `wb_rlt_cuts`, `boundary_rlt_cuts`, `k5_cuts`, `wb_k5_cuts`), including
     non-power-of-2 rational weights (`math.lcm` scaling), c1-free cut mode,
     pointwise/matrix `wb_k5_cuts` oracle, and adversarial NCs.
  4. Unified `verify_lower.py` auto-dispatch across single-leaf & multi-leaf schemas
     (including `exact_u_random_offset_1d_bessel_wrapped_v2`).

Zero third-party dependencies, zero assert statements, safe under `python -O -I`.
"""
from __future__ import annotations

import ast
import copy
import json
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify as ub_v
import verify_bundle_upstream as vb
import verify_global_c1_rlt_tri as vg
import verify_lower as vl
import verify_lower_base as vbase
import verify_lower_c1_rlt_tri as v4
import verify_lower_tri as vt


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"UNIT TEST FAILED: {msg}")


def test_zero_asserts() -> None:
    py_files = sorted(HERE.glob("*.py"))
    _check(len(py_files) >= 7, f"Expected >=7 verifier .py files, found {len(py_files)}")
    for f in py_files:
        tree = ast.parse(f.read_text(encoding="utf-8"), filename=str(f))
        n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
        _check(n_assert == 0, f"{f.name} contains {n_assert} forbidden assert statements")


def test_ub_hardening() -> None:
    # Small valid N=4, D=10 witness: sum=20=(4//2)*10
    q = [2, 8, 5, 5]
    exact, _, _ = ub_v.verify_witness(q, 10)
    # Direct max over shifts: m=3 (off=0): 2*8 + 8*2 + 5*5 + 5*5 = 82; m=2 (off=-1): 2*2 + 8*5 + 5*5 = 69;
    # m=4 (off=1): 8*8 + 5*2 + 5*5 = 99 -> 99 / ((4*100)//2) = 99/200
    _check(exact == Fraction(99, 200), f"Unexpected UB exact {exact}")

    payload = {
        "N": 4,
        "denominator": 10,
        "values": q,
        "exact_upper_bound": {"numerator": "99", "denominator": "200"},
    }
    q2, D2, en, ed = ub_v.parse_ub_payload(payload)
    _check(q2 == q and D2 == 10 and en == 99 and ed == 200, "parse_ub_payload mismatch")
    ub_v.run_negative_controls(q2, D2, data=payload)

    for bad_payload in (
        {**payload, "N": True},
        {**payload, "N": 6},
        {**payload, "denominator": 10.0},
        {**payload, "denominator": True},
        {**payload, "values": [True, 8, 5, 5]},
        {**payload, "values": [2.0, 8, 5, 5]},
        {**payload, "exact_upper_bound": {"numerator": "99.0", "denominator": "200"}},
        {**payload, "exact_upper_bound": {"numerator": True, "denominator": "200"}},
    ):
        raised = False
        try:
            ub_v.parse_ub_payload(bad_payload)
        except ValueError:
            raised = True
        _check(raised, f"UB parser failed to reject {bad_payload!r}")


def _make_synthetic_leaf(n: int = 8) -> dict:
    m = n + 1
    mu = [0.0] * (2 * n + 1)
    mu[n] = 1.0  # N_pos = 1.0
    return {
        "formulation": "exact_u_random_offset_1d_bessel_cuts",
        "bessel_const_num": 4,
        "n": n,
        "h_lo": "0",
        "h_hi": "1/1000",
        "mu": mu,
        "lam": [100.0] * m,
        "nu": [0.0] * m,
        "alpha": 0.0,
        "beta": 0.0,
        "gamma0": 100.0,
        "gamma1": 0.0,
        "gamma2": 100.0,
        "s0": 0.0,
        "s1": 0.0,
        "cert_lb_arb_lower": -1000.0,
    }


def _make_synthetic_n8_leaf() -> dict:
    return _make_synthetic_leaf(8)


def test_all_cut_families_synthetic() -> None:
    base_leaf = _make_synthetic_n8_leaf()
    res_base = v4.verify_leaf_c1_rlt_tri(base_leaf, 0, check_claimed_lb=True)
    _check(not res_base["c1_active"], "c1_active should be False for exact_u_random_offset_1d_bessel_cuts")
    base_fr = res_base["cert_exact_fr"]
    # N_pos = 1, so denominator is 4 * N_pos = 4

    w_str = "1/300"
    w_fr = Fraction(1, 300)

    cases = [
        ("rlt_cuts", [[1, 2, 1, -1, w_str]], w_fr / 4),
        ("tri_cuts", [[1, 2, 3, 1, -1, -1, w_str]], w_fr / 4),
        ("wb_tri_cuts", [[-1, 2, 5, 1, -1, -1, w_str]], w_fr / 4),
        ("wb_rlt_cuts", [[-1, 3, 1, -1, w_str]], w_fr / 4),
        ("boundary_rlt_cuts", [[0, 8, 1, w_str], [0, 3, -1, w_str], [4, 8, 1, w_str]], (Fraction(1, 6) + Fraction(1, 2) + Fraction(1, 2)) * w_fr / 4),
        ("k5_cuts", [[1, 2, 4, 6, 7, 1, -1, 1, -1, 1, w_str]], (2 * w_fr) / 4),
        ("wb_k5_cuts", [[-1, 1, 3, 5, 7, 1, -1, 1, -1, 1, w_str]], (2 * w_fr) / 4),
    ]

    for key, cuts_val, expected_delta in cases:
        leaf = copy.deepcopy(base_leaf)
        leaf[key] = cuts_val
        res = v4.verify_leaf_c1_rlt_tri(leaf, 0, check_claimed_lb=True)
        got_delta = base_fr - res["cert_exact_fr"]
        _check(got_delta == expected_delta, f"{key}: delta {got_delta} != expected {expected_delta}")

    # Combine ALL 7 cut families simultaneously (also mix float & rational weights)
    combo = copy.deepcopy(base_leaf)
    total_delta = Fraction(0)
    for key, cuts_val, expected_delta in cases:
        combo[key] = cuts_val
        total_delta += expected_delta
    res_combo = v4.verify_leaf_c1_rlt_tri(combo, 0, check_claimed_lb=True)
    _check(base_fr - res_combo["cert_exact_fr"] == total_delta, "Combined 7-cut delta mismatch")
    _check(
        res_combo["num_k5_cuts"] == 1 and res_combo["num_wb_k5_cuts"] == 1 and res_combo["num_boundary_rlt_cuts"] == 3,
        "Cut counts mismatch",
    )
    combo["cert_lb_arb_lower"] = res_combo["cert_lb"]

    # Verify via unified auto-dispatcher
    mode, res_auto = vl.verify_any_certificate(combo, check_claimed_lb=True)
    _check(mode == "single_c1_cuts" and res_auto["cert_exact_fr"] == res_combo["cert_exact_fr"], "Auto-dispatch mismatch")

    # Run full adversarial negative controls on the n=8 leaf
    nc_count = v4.run_negative_controls_c1_rlt_tri(combo)
    _check(nc_count >= 56, f"Expected >= 56 adversarial negative controls, ran {nc_count}")

    # Test fail-closed rejection on nonzero alpha_c1 in c1-free formulation & unknown cut key
    bad_c1_free = copy.deepcopy(base_leaf)
    bad_c1_free["alpha_c1"] = 1.0
    raised = False
    try:
        v4.verify_leaf_c1_rlt_tri(bad_c1_free, 0, check_claimed_lb=False)
    except v4.VerificationError:
        raised = True
    _check(raised, "Failed to reject non-zero alpha_c1 in exact_u_random_offset_1d_bessel_cuts")

    # Test 2-leaf global cover in c1-free cut mode via verify_any_certificate
    l0 = copy.deepcopy(combo)
    l0["h_lo"] = "0"
    l0["h_hi"] = "1/2"
    l1 = copy.deepcopy(base_leaf)
    l1["h_lo"] = "1/2"
    l1["h_hi"] = "1"
    global_cert = {
        "bessel_const_num": 4,
        "leaves": [l0, l1],
    }
    mode_g, res_g = vl.verify_any_certificate(global_cert, check_claimed_lb=True)
    _check(mode_g == "global_tri" and res_g["num_leaves"] == 2, f"Global c1-free dispatch failed: {mode_g}")


def test_wb_k5_oracle() -> None:
    base_leaf = _make_synthetic_n8_leaf()
    res_base = v4.verify_leaf_c1_rlt_tri(base_leaf, 0, check_claimed_lb=True)
    base_fr = res_base["cert_exact_fr"]
    w_str = "1/300"
    w_fr = Fraction(1, 300)

    # 1. Zero-weight wb_k5_cuts yields exact zero delta
    for zero_w in ("0", 0.0):
        leaf_z = copy.deepcopy(base_leaf)
        leaf_z["wb_k5_cuts"] = [[-1, 1, 2, 4, 6, -1, 1, -1, 1, -1, zero_w]]
        res_z = v4.verify_leaf_c1_rlt_tri(leaf_z, 0, check_claimed_lb=True)
        _check(res_z["cert_exact_fr"] == base_fr, f"Zero-weight wb_k5_cuts ({zero_w!r}) changed exact LB")

    # 2. n = 4 vs n = 5 boundary (empty [] allowed at n=4; non-empty requires n>=5)
    leaf_n4 = _make_synthetic_leaf(4)
    leaf_n4["wb_k5_cuts"] = []
    res_n4_empty = v4.verify_leaf_c1_rlt_tri(leaf_n4, 0, check_claimed_lb=True)
    _check(res_n4_empty["num_wb_k5_cuts"] == 0, "Empty wb_k5_cuts failed at n=4")

    leaf_n4_bad = copy.deepcopy(leaf_n4)
    leaf_n4_bad["wb_k5_cuts"] = [[1, 1, 2, 3, 4, 1, 1, 1, 1, 1, w_str]]
    raised_n4 = False
    try:
        v4.verify_leaf_c1_rlt_tri(leaf_n4_bad, 0, check_claimed_lb=False)
    except v4.VerificationError:
        raised_n4 = True
    _check(raised_n4, "Non-empty wb_k5_cuts failed to reject at n=4")

    leaf_n5 = _make_synthetic_leaf(5)
    res_n5_base = v4.verify_leaf_c1_rlt_tri(leaf_n5, 0, check_claimed_lb=True)
    leaf_n5_cut = copy.deepcopy(leaf_n5)
    leaf_n5_cut["wb_k5_cuts"] = [[1, 1, 2, 3, 4, 1, 1, 1, 1, 1, w_str]]
    res_n5_cut = v4.verify_leaf_c1_rlt_tri(leaf_n5_cut, 0, check_claimed_lb=True)
    _check(res_n5_base["cert_exact_fr"] - res_n5_cut["cert_exact_fr"] == (2 * w_fr) / 4, "n=5 wb_k5 delta mismatch")

    # 3. Single-leaf & 2-leaf global auto-dispatch for wrapped_v2 and exact_u_n3 + wb_k5_cuts-only
    leaf_wv2 = copy.deepcopy(base_leaf)
    leaf_wv2["formulation"] = "exact_u_random_offset_1d_bessel_wrapped_v2"
    leaf_wv2["wb_k5_cuts"] = [[-1, 1, 2, 4, 6, -1, 1, -1, 1, -1, w_str]]
    mode_wv2, res_wv2 = vl.verify_any_certificate(leaf_wv2, check_claimed_lb=True)
    _check(
        mode_wv2 == "single_c1_cuts" and base_fr - res_wv2["cert_exact_fr"] == Fraction(1, 600),
        "Single-leaf wrapped_v2 dispatch or exact delta mismatch",
    )

    l0_wv2 = copy.deepcopy(leaf_wv2)
    l0_wv2["h_lo"] = "0"
    l0_wv2["h_hi"] = "1/2"
    l1_base = copy.deepcopy(base_leaf)
    l1_base["formulation"] = "exact_u_n3"
    l1_base["h_lo"] = "1/2"
    l1_base["h_hi"] = "1"
    mode_g_wv2, res_g_wv2 = vl.verify_any_certificate({"bessel_const_num": 4, "leaves": [l0_wv2, l1_base]}, check_claimed_lb=True)
    _check(mode_g_wv2 == "global_tri" and res_g_wv2["num_leaves"] == 2, f"2-leaf wrapped_v2 dispatch failed: {mode_g_wv2}")

    leaf_n3_wbk5 = copy.deepcopy(base_leaf)
    leaf_n3_wbk5["formulation"] = "exact_u_n3"
    leaf_n3_wbk5["wb_k5_cuts"] = [[1, 1, 2, 4, 6, 1, 1, -1, 1, -1, w_str]]
    mode_n3, res_n3 = vl.verify_any_certificate(leaf_n3_wbk5, check_claimed_lb=True)
    _check(
        mode_n3 == "single_c1_cuts" and base_fr - res_n3["cert_exact_fr"] == Fraction(1, 600),
        f"exact_u_n3 + wb_k5_cuts-only dispatch bypass! got mode={mode_n3}",
    )

    # 4. Exact M_int diff oracle & pointwise relaxation monotonicity (both sb=-1 and sb=+1)
    captured: list[tuple[list[list[int]], int]] = []
    orig_prove_pd = vb.exact_int_prove_pd

    def _capture_pd(M_int: list[list[int]], S: int, label: str) -> tuple[str, str]:
        captured.append(([row[:] for row in M_int], S))
        return orig_prove_pd(M_int, S, label)

    def _quad_form(M_int: list[list[int]], S: int, v: list[Fraction]) -> Fraction:
        total = Fraction(0)
        d = len(v)
        for r in range(d):
            vr = v[r]
            if vr == 0:
                continue
            row = M_int[r]
            for c in range(d):
                vc = v[c]
                if vc != 0 and row[c] != 0:
                    total += row[c] * vr * vc
        return total / S

    n = base_leaf["n"]
    d = n + 3
    rng = random.Random(20261129)

    try:
        vb.exact_int_prove_pd = _capture_pd
        captured.clear()
        res_b = v4.verify_leaf_c1_rlt_tri(base_leaf, 0, check_claimed_lb=True)
        M_base, S_base = captured[0]

        for sb_val, vs, bw_val, bs in (
            (-1, (1, 2, 4, 6), -1, (1, -1, 1, -1)),
            (1, (1, 3, 5, 7), 1, (-1, 1, 1, -1)),
        ):
            leaf_c = copy.deepcopy(base_leaf)
            leaf_c["formulation"] = "exact_u_random_offset_1d_bessel_wrapped_v2"
            leaf_c["wb_k5_cuts"] = [[sb_val, vs[0], vs[1], vs[2], vs[3], bw_val, bs[0], bs[1], bs[2], bs[3], w_str]]
            captured.clear()
            res_c = v4.verify_leaf_c1_rlt_tri(leaf_c, 0, check_claimed_lb=True)
            M_cut, S_cut = captured[0]
            _check(res_b["cert_exact_fr"] - res_c["cert_exact_fr"] == Fraction(1, 600), f"sb={sb_val} exact delta mismatch")

            expected_diff: dict[tuple[int, int], Fraction] = {}
            for p_idx in range(4):
                vp = vs[p_idx]
                bp = bs[p_idx]
                d0 = Fraction(bw_val * bp, 2) * w_fr
                dn = Fraction(bw_val * bp * sb_val, 2) * w_fr
                expected_diff[(2, vp + 2)] = d0
                expected_diff[(vp + 2, 2)] = d0
                expected_diff[(n + 2, vp + 2)] = dn
                expected_diff[(vp + 2, n + 2)] = dn
                for q_idx in range(p_idx + 1, 4):
                    vq = vs[q_idx]
                    dpq = Fraction(bp * bs[q_idx], 2) * w_fr
                    expected_diff[(vp + 2, vq + 2)] = dpq
                    expected_diff[(vq + 2, vp + 2)] = dpq

            for r in range(d):
                for c in range(d):
                    got_d = Fraction(M_base[r][c], S_base) - Fraction(M_cut[r][c], S_cut)
                    exp_d = expected_diff.get((r, c), Fraction(0))
                    _check(got_d == exp_d, f"M_int diff mismatch at ({r},{c}) for sb={sb_val}: {got_d} != {exp_d}")

            # Build 50 random admissible (u, z) vectors + 32 extreme corners at u=1/3
            test_vectors: list[list[Fraction]] = []
            for _ in range(50):
                u = Fraction(rng.randint(1, 999), 1000)
                z = [Fraction(0)] * (n + 1)
                z[0] = (1 - u) * Fraction(rng.randint(-100, 100), 100)
                z[n] = u * Fraction(rng.randint(-100, 100), 100)
                for idx in range(1, n):
                    z[idx] = Fraction(rng.randint(-100, 100), 100)
                test_vectors.append([Fraction(1), u - Fraction(1, 2)] + z)

            u_c = Fraction(1, 3)
            for mask in range(32):
                s_b_ext = 1 if (mask & 1) else -1
                z = [Fraction(0)] * (n + 1)
                z[0] = s_b_ext * (1 - u_c)
                z[n] = (s_b_ext * sb_val) * u_c  # guarantees z_0 + sb*z_n = s_b_ext in {-1, +1}
                for p_idx in range(4):
                    z[vs[p_idx]] = Fraction(1 if (mask & (1 << (p_idx + 1))) else -1)
                test_vectors.append([Fraction(1), u_c - Fraction(1, 2)] + z)

            saw_zero_corner = False
            base_const = 4 * res_b["cert_exact_fr"]
            cut_const = 4 * res_c["cert_exact_fr"]
            for v in test_vectors:
                z = v[2:]
                b_val = z[0] + sb_val * z[n]
                _check(abs(b_val) <= 1, f"|z_0 + sb*z_n| > 1: {b_val}")
                q_cut = Fraction(2)
                for p_idx in range(4):
                    q_cut += bw_val * bs[p_idx] * b_val * z[vs[p_idx]]
                    for q_idx in range(p_idx + 1, 4):
                        q_cut += bs[p_idx] * bs[q_idx] * z[vs[p_idx]] * z[vs[q_idx]]
                _check(q_cut >= 0, f"wb_k5 inequality violated: Q_cut={q_cut}")
                if q_cut == 0:
                    saw_zero_corner = True
                lhs = cut_const + _quad_form(M_cut, S_cut, v)
                rhs = base_const + _quad_form(M_base, S_base, v)
                _check(lhs == rhs - w_fr * q_cut, f"Pointwise algebraic identity mismatch: {lhs} != {rhs - w_fr * q_cut}")
                _check(lhs <= rhs, f"Pointwise monotonicity violated: {lhs} > {rhs}")
            _check(saw_zero_corner, f"Expected tight Q_cut == 0 corner for sb={sb_val}")
    finally:
        vb.exact_int_prove_pd = orig_prove_pd

    # 5. M_int PD tightness rejection when w is too large
    leaf_pd_fail = copy.deepcopy(base_leaf)
    leaf_pd_fail["wb_k5_cuts"] = [[1, 1, 2, 4, 6, 1, 1, 1, 1, 1, "250"]]
    raised_pd = False
    try:
        v4.verify_leaf_c1_rlt_tri(leaf_pd_fail, 0, check_claimed_lb=False)
    except v4.VerificationError:
        raised_pd = True
    _check(raised_pd, "Excessive wb_k5_cuts weight failed to trigger M_int PD rejection")


def test_k5_on_n380_leaf2() -> None:
    ref_n380 = (
        HERE.parent.parent
        / "random_breakthrough_idea_generator"
        / "publish_erdos_record"
        / "c1b_lower_n380_idea4"
        / "cert_global_c1_rlt_tri_n380.json"
    )
    if not ref_n380.is_file():
        return
    data = json.loads(ref_n380.read_text(encoding="utf-8"))
    leaf2 = copy.deepcopy(data["leaves"][2])
    res0 = v4.verify_leaf_c1_rlt_tri(leaf2, 2, check_claimed_lb=True, warn_c1=False)
    N_pos = sum(
        Fraction(x) * (Fraction(1, 2) if abs(idx - leaf2["n"]) == leaf2["n"] else Fraction(1))
        for idx, x in enumerate(leaf2["mu"])
        if Fraction(x) > 0
    )
    w_test = 1e-8
    leaf2["k5_cuts"] = [[1, 2, 3, 4, 5, 1, -1, 1, -1, 1, w_test]]
    res1 = v4.verify_leaf_c1_rlt_tri(leaf2, 2, check_claimed_lb=False, warn_c1=False)
    expected_delta = (2 * Fraction(w_test)) / (4 * N_pos)
    _check(res0["cert_exact_fr"] - res1["cert_exact_fr"] == expected_delta, "n=380 Leaf 2 k5_cuts exact delta mismatch")
    raised_stale = False
    try:
        v4.verify_leaf_c1_rlt_tri(leaf2, 2, check_claimed_lb=True, warn_c1=False)
    except v4.VerificationError:
        raised_stale = True
    _check(raised_stale, "Stale claim check failed to reject after adding k5_cuts cost")


def test_wb_k5_on_n380_leaf2() -> None:
    ref_n380 = (
        HERE.parent.parent
        / "random_breakthrough_idea_generator"
        / "publish_erdos_record"
        / "c1b_lower_n380_idea4"
        / "cert_global_c1_rlt_tri_n380.json"
    )
    if not ref_n380.is_file():
        return
    data = json.loads(ref_n380.read_text(encoding="utf-8"))
    leaf2 = copy.deepcopy(data["leaves"][2])
    res0 = v4.verify_leaf_c1_rlt_tri(leaf2, 2, check_claimed_lb=True, warn_c1=False)
    N_pos = sum(
        Fraction(x) * (Fraction(1, 2) if abs(idx - leaf2["n"]) == leaf2["n"] else Fraction(1))
        for idx, x in enumerate(leaf2["mu"])
        if Fraction(x) > 0
    )
    w_test = 1e-8
    leaf2["wb_k5_cuts"] = [[-1, 1, 2, 3, 4, 1, -1, 1, -1, 1, w_test]]
    res1 = v4.verify_leaf_c1_rlt_tri(leaf2, 2, check_claimed_lb=False, warn_c1=False)
    expected_delta = (2 * Fraction(w_test)) / (4 * N_pos)
    _check(res0["cert_exact_fr"] - res1["cert_exact_fr"] == expected_delta, "n=380 Leaf 2 wb_k5_cuts exact delta mismatch")
    raised_stale = False
    try:
        v4.verify_leaf_c1_rlt_tri(leaf2, 2, check_claimed_lb=True, warn_c1=False)
    except v4.VerificationError:
        raised_stale = True
    _check(raised_stale, "Stale claim check failed to reject after adding wb_k5_cuts cost")


def test_fail_closed_schema_hardening() -> None:
    bad_cut_keys = ("wb_k5_cuts_fake", "tri_cuts_v2", "magic_cut_test", "cuts_extra")

    def _expect_ve(fn, msg: str) -> None:
        try:
            fn()
        except v4.VerificationError:
            return
        raise RuntimeError(f"UNIT TEST FAILED: {msg}")

    leaf_cuts = _make_synthetic_n8_leaf()
    leaf_base = _make_synthetic_n8_leaf()
    leaf_base["formulation"] = "exact_u_n3"
    leaf_tri = _make_synthetic_n8_leaf()
    leaf_tri["formulation"] = "exact_u_random_offset_1d_bessel_metric_triangle"
    leaf_wv2 = _make_synthetic_n8_leaf()
    leaf_wv2["formulation"] = "exact_u_random_offset_1d_bessel_wrapped_v2"

    # 1. Single-leaf unknown cut-like keys across all formulations and entry points
    for bad_key in bad_cut_keys:
        for val in ([], [[1, 2, 1e-3]]):
            for base_obj, fn_label, call_fn in (
                (leaf_cuts, "v4.verify_leaf_c1_rlt_tri", lambda x: v4.verify_leaf_c1_rlt_tri(x, 0, check_claimed_lb=False)),
                (leaf_cuts, "vl.verify_any_certificate(cuts)", lambda x: vl.verify_any_certificate(x, check_claimed_lb=False)),
                (leaf_base, "vl.verify_any_certificate(base)", lambda x: vl.verify_any_certificate(x, check_claimed_lb=False)),
                (leaf_tri, "vt.verify_leaf_exact_stdlib_tri", lambda x: vt.verify_leaf_exact_stdlib_tri(x, 0, check_claimed_lb=False)),
                (leaf_wv2, "vl.verify_any_certificate(wrapped_v2)", lambda x: vl.verify_any_certificate(x, check_claimed_lb=False)),
            ):
                mut = copy.deepcopy(base_obj)
                mut[bad_key] = val
                _expect_ve(lambda f=call_fn, m=mut: f(m), f"{fn_label} accepted unknown cut key {bad_key!r}={val!r}")

    # 2. Global certificates (global_base, global_tri, global_c1)
    # 2a. global_base (2 leaves covering [0, 6/1000] and [6/1000, 1])
    gb_l0 = copy.deepcopy(leaf_base)
    gb_l0["h_lo"] = "0"
    gb_l0["h_hi"] = "6/1000"
    gb_l1 = copy.deepcopy(leaf_base)
    gb_l1["h_lo"] = "6/1000"
    gb_l1["h_hi"] = "1"
    global_base_cert = {
        "bessel_const_num": 4,
        "num_leaves": 2,
        "global_certified_lb": -1000.0,
        "leaves": [gb_l0, gb_l1],
    }
    mode_gb, res_gb = vl.verify_any_certificate(global_base_cert, check_claimed_lb=True)
    _check(mode_gb == "global_base" and res_gb["num_leaves"] == 2, f"Valid global_base failed: {mode_gb}")
    vbase.run_negative_controls(global_base_cert)

    # 2b. global_tri (2 leaves covering [0, 1])
    gt_l0 = copy.deepcopy(leaf_cuts)
    gt_l0["h_lo"] = "0"
    gt_l0["h_hi"] = "1/2"
    gt_l1 = copy.deepcopy(leaf_base)
    gt_l1["h_lo"] = "1/2"
    gt_l1["h_hi"] = "1"
    global_tri_cert = {
        "bessel_const_num": 4,
        "num_leaves": 2,
        "global_certified_lb": -1000.0,
        "leaves": [gt_l0, gt_l1],
    }
    mode_gt, res_gt = vl.verify_any_certificate(global_tri_cert, check_claimed_lb=True)
    _check(mode_gt == "global_tri" and res_gt["num_leaves"] == 2, f"Valid global_tri failed: {mode_gt}")
    global_tri_cert["leaves"][0]["cert_lb_arb_lower"] = res_gt["results"][0]["cert_lb"]
    vt.run_negative_controls_global(global_tri_cert)

    # 2c. global_c1 (2 c1 subleaves covering [0, 1/2] x [0, 1] + 1 outer leaf [1/2, 1])
    gc_c1_a = copy.deepcopy(leaf_cuts)
    gc_c1_a["h_lo"] = "0"
    gc_c1_a["h_hi"] = "1/2"
    gc_c1_a["c1_lo"] = "0"
    gc_c1_a["c1_hi"] = "1/2"
    gc_c1_b = copy.deepcopy(leaf_cuts)
    gc_c1_b["h_lo"] = "0"
    gc_c1_b["h_hi"] = "1/2"
    gc_c1_b["c1_lo"] = "1/2"
    gc_c1_b["c1_hi"] = "1"
    gc_outer = copy.deepcopy(leaf_base)
    gc_outer["h_lo"] = "1/2"
    gc_outer["h_hi"] = "1"
    global_c1_cert = {
        "bessel_const_num": 4,
        "num_leaves": 3,
        "global_certified_lb": -1000.0,
        "leaves": [gc_c1_a, gc_c1_b, gc_outer],
    }
    mode_gc, res_gc = vl.verify_any_certificate(global_c1_cert, check_claimed_lb=True)
    _check(mode_gc == "global_c1" and res_gc["num_leaves"] == 3, f"Valid global_c1 failed: {mode_gc}")
    lim_idx_gc = res_gc["limiter"]["idx"]
    global_c1_cert["leaves"][lim_idx_gc]["cert_lb_arb_lower"] = res_gc["limiter"]["cert_lb"]
    vg.run_negative_controls_global(global_c1_cert, lim_idx_gc)

    # Reject all 4 unknown cut-like keys in all 3 global modes (both via verify_any_certificate & direct verifier)
    for bad_key in bad_cut_keys:
        for cert_obj, direct_fn, label in (
            (global_base_cert, lambda c: vbase.verify_global_base(c, check_claimed_lb=False), "global_base"),
            (global_tri_cert, lambda c: vt.verify_global_certificate_tri(c, check_claimed_lb=False), "global_tri"),
            (global_c1_cert, lambda c: vg.verify_global_21leaf(c, check_claimed_lb=False, warn_c1=False), "global_c1"),
        ):
            mut = copy.deepcopy(cert_obj)
            mut["leaves"][0][bad_key] = []
            _expect_ve(lambda m=mut: vl.verify_any_certificate(m, check_claimed_lb=False), f"vl accepted {bad_key!r} in {label}")
            _expect_ve(lambda f=direct_fn, m=mut: f(m), f"direct {label} accepted {bad_key!r}")

    # Reject num_leaves != len(leaves) and invalid num_leaves types in all 3 global modes
    for cert_obj, direct_fn, label in (
        (global_base_cert, lambda c: vbase.verify_global_base(c, check_claimed_lb=False), "global_base"),
        (global_tri_cert, lambda c: vt.verify_global_certificate_tri(c, check_claimed_lb=False), "global_tri"),
        (global_c1_cert, lambda c: vg.verify_global_21leaf(c, check_claimed_lb=False, warn_c1=False), "global_c1"),
    ):
        n_actual = len(cert_obj["leaves"])
        for bad_nl in (n_actual + 1, n_actual - 1, True, float(n_actual), str(n_actual)):
            mut = copy.deepcopy(cert_obj)
            mut["num_leaves"] = bad_nl
            _expect_ve(lambda m=mut: vl.verify_any_certificate(m, check_claimed_lb=False), f"vl accepted num_leaves={bad_nl!r} in {label}")
            _expect_ve(lambda f=direct_fn, m=mut: f(m), f"direct {label} accepted num_leaves={bad_nl!r}")


def main() -> None:
    t0 = time.time()
    test_zero_asserts()
    test_ub_hardening()
    test_all_cut_families_synthetic()
    test_fail_closed_schema_hardening()
    test_wb_k5_oracle()
    test_k5_on_n380_leaf2()
    test_wb_k5_on_n380_leaf2()
    print(f"ALL UNIT TESTS PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
