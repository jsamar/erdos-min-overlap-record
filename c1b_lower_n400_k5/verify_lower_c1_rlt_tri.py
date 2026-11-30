#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Python Exact-Integer/Fraction Verifier for Erdős #36 (C_1b)
Lower Bound Certificates with Modular Cutting Planes:
  - rlt_cuts          : [i, j, si, sj, w]
  - tri_cuts          : [i, j, k, sij, sjk, sik, w]
  - wb_tri_cuts       : [sb, i, j, sbi, sbj, sij, w]
  - wb_rlt_cuts       : [sb, i, s1, s2, w]
  - boundary_rlt_cuts : [a, b, sgn, w]
  - k5_cuts           : [v0, v1, v2, v3, v4, b0, b1, b2, b3, b4, w]
  - wb_k5_cuts        : [sb, v1, v2, v3, v4, bw, b1, b2, b3, b4, w]

Supports both:
  1. Legacy c1-branching leaves (`exact_u_random_offset_1d_bessel_c1_rlt_triangle`,
     emitting a [WARNING] when alpha_c1 > 0 or beta_c1 != 0 due to the c1 Bessel
     phase-shift/variance gap), AND
  2. Clean c1-free cut-enabled leaves (`exact_u_random_offset_1d_bessel_cuts`,
     `exact_u_random_offset_1d_bessel_wrapped_v2`,
     `exact_u_random_offset_1d_bessel_metric_triangle`, `exact_u_n3`, or c1-triangle
     leaves with alpha_c1 == 0 and beta_c1 == 0).

Zero third-party dependencies (Python 3 stdlib only), zero assert statements,
safe under `python -O -I` from any working directory.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
UPSTREAM_DIR = HERE
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_bundle_upstream as vb

VerificationError = vb.VerificationError
require = vb.require
require_finite_float = vb.require_finite_float
require_strict_int = vb.require_strict_int
parse_rational_strict = vb.parse_rational_strict

SUPPORTED_CUT_KEYS = frozenset(
    {
        "rlt_cuts",
        "tri_cuts",
        "wb_tri_cuts",
        "wb_rlt_cuts",
        "boundary_rlt_cuts",
        "k5_cuts",
        "wb_k5_cuts",
    }
)

SUPPORTED_FORMULATIONS = (
    "exact_u_random_offset_1d_bessel_c1_rlt_triangle",
    "exact_u_random_offset_1d_bessel_cuts",
    "exact_u_random_offset_1d_bessel_wrapped_v2",
    "exact_u_random_offset_1d_bessel_metric_triangle",
    "exact_u_n3",
)


def reject_unknown_cut_keys(leaf: dict, leaf_idx: int) -> None:
    """Fail closed if a leaf carries any unrecognized key containing 'cut'."""
    for key in leaf:
        kl = str(key).lower()
        if "cut" in kl and key not in SUPPORTED_CUT_KEYS:
            raise VerificationError(
                f"Leaf {leaf_idx}: unsupported cut key {key!r} (supported: {sorted(SUPPORTED_CUT_KEYS)})"
            )


def parse_nonneg_weight(val: object, name: str) -> Fraction:
    """Parse a non-negative finite float, int, or rational string weight into exact Fraction."""
    if isinstance(val, bool) or val is None:
        raise VerificationError(f"{name} must be a non-negative number or rational string (got {type(val).__name__})")
    if isinstance(val, (int, float)):
        w = require_finite_float(val, name)
        require(w >= 0.0, f"{name}: negative weight w={w}")
        return Fraction(w)
    if isinstance(val, str):
        s = val.strip()
        require(bool(s) and len(s) <= 128, f"{name}: invalid rational weight string {val!r}")
        fr = parse_rational_strict(s, name)
        require(fr >= 0, f"{name}: negative weight w={fr}")
        return fr
    raise VerificationError(f"{name} must be a number or rational string (got {type(val).__name__})")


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
        w_fr = parse_nonneg_weight(item[4], f"leaf[{leaf_idx}].rlt_cuts[{c_idx}].w")
        cuts.append((i, j, si, sj, w_fr))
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
        w_fr = parse_nonneg_weight(item[6], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].w")
        cuts.append((i, j, k, sij, sjk, sik, w_fr))
    return cuts


def parse_and_validate_wb_tri_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[int, int, int, int, int, int, Fraction]]:
    """Parse wrapped-boundary (z0 + sb*zn) 3-point metric triangle cuts: [sb, i, j, sbi, sbj, sij, w]."""
    raw = leaf.get("wb_tri_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: wb_tri_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 7, f"Leaf {leaf_idx} wb_tri_cuts[{c_idx}]: expected 7-element list")
        sb = require_strict_int(item[0], f"leaf[{leaf_idx}].wb_tri_cuts[{c_idx}].sb")
        require(sb in (-1, 1), f"Leaf {leaf_idx} wb_tri_cuts[{c_idx}]: sb={sb} must be in {{-1,+1}}")
        i = require_strict_int(item[1], f"leaf[{leaf_idx}].wb_tri_cuts[{c_idx}].i")
        j = require_strict_int(item[2], f"leaf[{leaf_idx}].wb_tri_cuts[{c_idx}].j")
        require(1 <= i < j <= n - 1, f"Leaf {leaf_idx} wb_tri_cuts[{c_idx}]: indices ({i},{j}) must satisfy 1 <= i < j <= {n-1}")
        sbi = require_strict_int(item[3], f"leaf[{leaf_idx}].wb_tri_cuts[{c_idx}].sbi")
        sbj = require_strict_int(item[4], f"leaf[{leaf_idx}].wb_tri_cuts[{c_idx}].sbj")
        sij = require_strict_int(item[5], f"leaf[{leaf_idx}].wb_tri_cuts[{c_idx}].sij")
        require(sbi in (-1, 1) and sbj in (-1, 1) and sij in (-1, 1), f"Leaf {leaf_idx} wb_tri_cuts[{c_idx}]: signs must be in {{-1,+1}}")
        require(sbi * sbj * sij == 1, f"Leaf {leaf_idx} wb_tri_cuts[{c_idx}]: invalid sign product {sbi*sbj*sij} (must be +1)")
        w_fr = parse_nonneg_weight(item[6], f"leaf[{leaf_idx}].wb_tri_cuts[{c_idx}].w")
        cuts.append((sb, i, j, sbi, sbj, sij, w_fr))
    return cuts


def parse_and_validate_wb_rlt_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[int, int, int, int, Fraction]]:
    """Parse wrapped-boundary RLT cuts: [sb, i, s1, s2, w] for (1 + s1*(z0 + sb*zn))(1 + s2*z_i) >= 0."""
    raw = leaf.get("wb_rlt_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: wb_rlt_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 5, f"Leaf {leaf_idx} wb_rlt_cuts[{c_idx}]: expected 5-element list")
        sb = require_strict_int(item[0], f"leaf[{leaf_idx}].wb_rlt_cuts[{c_idx}].sb")
        require(sb in (-1, 1), f"Leaf {leaf_idx} wb_rlt_cuts[{c_idx}]: sb={sb} must be in {{-1,+1}}")
        i = require_strict_int(item[1], f"leaf[{leaf_idx}].wb_rlt_cuts[{c_idx}].i")
        require(1 <= i <= n - 1, f"Leaf {leaf_idx} wb_rlt_cuts[{c_idx}]: index {i} must satisfy 1 <= i <= {n-1}")
        s1 = require_strict_int(item[2], f"leaf[{leaf_idx}].wb_rlt_cuts[{c_idx}].s1")
        s2 = require_strict_int(item[3], f"leaf[{leaf_idx}].wb_rlt_cuts[{c_idx}].s2")
        require(s1 in (-1, 1) and s2 in (-1, 1), f"Leaf {leaf_idx} wb_rlt_cuts[{c_idx}]: signs must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[4], f"leaf[{leaf_idx}].wb_rlt_cuts[{c_idx}].w")
        cuts.append((sb, i, s1, s2, w_fr))
    return cuts


def parse_and_validate_boundary_rlt_cuts(leaf: dict, leaf_idx: int, n: int) -> tuple[list[tuple[int, int, int, Fraction]], Fraction]:
    """Parse Sonny PR #469 boundary_rlt_cuts: [a, b, sgn, w] for |U_{0,n}| <= 1/6 and |U_{0,i}|, |U_{i,n}| <= 1/2."""
    raw = leaf.get("boundary_rlt_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: boundary_rlt_cuts must be a list")
    cuts = []
    bnd_cost = Fraction(0)
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 4, f"Leaf {leaf_idx} boundary_rlt_cuts[{c_idx}]: expected 4-element list")
        a = require_strict_int(item[0], f"leaf[{leaf_idx}].boundary_rlt_cuts[{c_idx}].a")
        b = require_strict_int(item[1], f"leaf[{leaf_idx}].boundary_rlt_cuts[{c_idx}].b")
        require(0 <= a <= n and 0 <= b <= n, f"Leaf {leaf_idx} boundary_rlt_cuts[{c_idx}]: indices ({a},{b}) out of [0,{n}]")
        sgn = require_strict_int(item[2], f"leaf[{leaf_idx}].boundary_rlt_cuts[{c_idx}].sgn")
        require(sgn in (-1, 1), f"Leaf {leaf_idx} boundary_rlt_cuts[{c_idx}]: sgn={sgn} must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[3], f"leaf[{leaf_idx}].boundary_rlt_cuts[{c_idx}].w")
        if a == 0 and b == n:
            bnd_cost += Fraction(1, 6) * w_fr
        elif (a == 0 and 1 <= b <= n - 1) or (1 <= a <= n - 1 and b == n):
            bnd_cost += Fraction(1, 2) * w_fr
        else:
            raise VerificationError(f"Leaf {leaf_idx} boundary_rlt_cuts[{c_idx}]: invalid pair ({a},{b})")
        cuts.append((a, b, sgn, w_fr))
    return cuts, bnd_cost


def parse_and_validate_k5_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[tuple[int, int, int, int, int], tuple[int, int, int, int, int], Fraction]]:
    """
    Parse K5 pentagonal cut-polytope facets: [v0, v1, v2, v3, v4, b0, b1, b2, b3, b4, w].
    Valid since sum_{0 <= p < q <= 4} b_p b_q z_{v_p} z_{v_q} >= -2 on [-1, 1]^5.
    """
    raw = leaf.get("k5_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: k5_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 11, f"Leaf {leaf_idx} k5_cuts[{c_idx}]: expected 11-element list")
        vs = tuple(require_strict_int(item[p], f"leaf[{leaf_idx}].k5_cuts[{c_idx}].v{p}") for p in range(5))
        require(
            1 <= vs[0] < vs[1] < vs[2] < vs[3] < vs[4] <= n - 1,
            f"Leaf {leaf_idx} k5_cuts[{c_idx}]: indices {vs} must satisfy 1 <= v0 < v1 < v2 < v3 < v4 <= {n-1}",
        )
        bs = tuple(require_strict_int(item[5 + p], f"leaf[{leaf_idx}].k5_cuts[{c_idx}].b{p}") for p in range(5))
        require(all(b in (-1, 1) for b in bs), f"Leaf {leaf_idx} k5_cuts[{c_idx}]: signs {bs} must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[10], f"leaf[{leaf_idx}].k5_cuts[{c_idx}].w")
        cuts.append((vs, bs, w_fr))
    return cuts


def parse_and_validate_wb_k5_cuts(
    leaf: dict, leaf_idx: int, n: int
) -> list[tuple[int, tuple[int, int, int, int], int, tuple[int, int, int, int], Fraction]]:
    """
    Parse wrapped-boundary K5 pentagonal facets: [sb, v1, v2, v3, v4, bw, b1, b2, b3, b4, w].
    With b(u) = z_0(u) + sb*z_n(u) in [-1, 1], valid inequality:
    2 + sum_{p=1}^4 bw*b_p*(U_{0,v_p} + sb*U_{n,v_p}) + sum_{1<=p<q<=4} b_p*b_q*U_{v_p,v_q} >= 0.
    """
    raw = leaf.get("wb_k5_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: wb_k5_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 11, f"Leaf {leaf_idx} wb_k5_cuts[{c_idx}]: expected 11-element list")
        sb = require_strict_int(item[0], f"leaf[{leaf_idx}].wb_k5_cuts[{c_idx}].sb")
        require(sb in (-1, 1), f"Leaf {leaf_idx} wb_k5_cuts[{c_idx}]: sb={sb} must be in {{-1,+1}}")
        vs = tuple(require_strict_int(item[1 + p], f"leaf[{leaf_idx}].wb_k5_cuts[{c_idx}].v{p + 1}") for p in range(4))
        require(
            1 <= vs[0] < vs[1] < vs[2] < vs[3] <= n - 1,
            f"Leaf {leaf_idx} wb_k5_cuts[{c_idx}]: indices {vs} must satisfy 1 <= v1 < v2 < v3 < v4 <= {n-1}",
        )
        bw = require_strict_int(item[5], f"leaf[{leaf_idx}].wb_k5_cuts[{c_idx}].bw")
        require(bw in (-1, 1), f"Leaf {leaf_idx} wb_k5_cuts[{c_idx}]: bw={bw} must be in {{-1,+1}}")
        bs = tuple(require_strict_int(item[6 + p], f"leaf[{leaf_idx}].wb_k5_cuts[{c_idx}].b{p + 1}") for p in range(4))
        require(all(b in (-1, 1) for b in bs), f"Leaf {leaf_idx} wb_k5_cuts[{c_idx}]: signs {bs} must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[10], f"leaf[{leaf_idx}].wb_k5_cuts[{c_idx}].w")
        cuts.append((sb, vs, bw, bs, w_fr))
    return cuts


def verify_leaf_c1_rlt_tri(
    leaf: dict,
    leaf_idx: int = 0,
    check_claimed_lb: bool = True,
    pi_bounds: tuple[Fraction, Fraction] | None = None,
    warn_c1: bool = True,
) -> dict:
    require(isinstance(leaf, dict), f"Leaf {leaf_idx} is not a JSON object")
    orig_form = leaf.get("formulation")
    require(
        orig_form in SUPPORTED_FORMULATIONS,
        f"Leaf {leaf_idx}: unexpected formulation {orig_form!r}",
    )
    reject_unknown_cut_keys(leaf, leaf_idx)

    pi_lo, pi_hi = pi_bounds if pi_bounds is not None else vb.compute_certified_pi_bounds()
    leaf_for_parse = dict(leaf)
    leaf_for_parse["formulation"] = "exact_u_n3"
    p = vb._parse_and_validate_leaf_fields(leaf_for_parse, leaf_idx)
    n, m = p["n"], p["m"]
    d = m + 2

    if orig_form == "exact_u_random_offset_1d_bessel_c1_rlt_triangle":
        alp_c1_f = require_finite_float(leaf.get("alpha_c1"), f"leaf[{leaf_idx}].alpha_c1")
        require(alp_c1_f >= 0.0, f"Leaf {leaf_idx}: alpha_c1 must be >= 0")
        bet_c1_f = require_finite_float(leaf.get("beta_c1"), f"leaf[{leaf_idx}].beta_c1")
        c1_active = (alp_c1_f > 0.0) or (bet_c1_f != 0.0)
        if c1_active:
            c1_lo_fr = parse_rational_strict(leaf.get("c1_lo"), f"leaf[{leaf_idx}].c1_lo")
            c1_hi_fr = parse_rational_strict(leaf.get("c1_hi"), f"leaf[{leaf_idx}].c1_hi")
            require(c1_lo_fr <= c1_hi_fr, f"Leaf {leaf_idx}: c1_lo > c1_hi")
            if warn_c1:
                print(
                    f"[WARNING] Leaf {leaf_idx}: legacy c1 Bessel branching "
                    f"(alpha_c1={alp_c1_f}, beta_c1={bet_c1_f}) uses midpoint nodes x_i=-1+(2i+1)/n "
                    "and var_c1=1/n^2, which has an O(1/n) phase-shift bias and violates the 1/n^2 Bessel "
                    "variance bound on admissible step functions; use c1-free mode (alpha_c1=0, beta_c1=0) "
                    "or fixed centered c1 for new certificates.",
                    file=sys.stderr,
                )
        else:
            require(("c1_lo" in leaf) == ("c1_hi" in leaf), f"Leaf {leaf_idx}: partial c1_lo/c1_hi specification")
            c1_lo_fr = parse_rational_strict(leaf["c1_lo"], f"leaf[{leaf_idx}].c1_lo") if "c1_lo" in leaf else Fraction(0)
            c1_hi_fr = parse_rational_strict(leaf["c1_hi"], f"leaf[{leaf_idx}].c1_hi") if "c1_hi" in leaf else Fraction(1)
            require(c1_lo_fr <= c1_hi_fr, f"Leaf {leaf_idx}: c1_lo > c1_hi")
    else:
        if "alpha_c1" in leaf and leaf["alpha_c1"] is not None:
            alp_c1_chk = require_finite_float(leaf["alpha_c1"], f"leaf[{leaf_idx}].alpha_c1")
            require(alp_c1_chk == 0.0, f"Leaf {leaf_idx}: non-zero alpha_c1={alp_c1_chk} forbidden in {orig_form!r}")
        if "beta_c1" in leaf and leaf["beta_c1"] is not None:
            bet_c1_chk = require_finite_float(leaf["beta_c1"], f"leaf[{leaf_idx}].beta_c1")
            require(bet_c1_chk == 0.0, f"Leaf {leaf_idx}: non-zero beta_c1={bet_c1_chk} forbidden in {orig_form!r}")
        alp_c1_f = 0.0
        bet_c1_f = 0.0
        c1_active = False
        require(("c1_lo" in leaf) == ("c1_hi" in leaf), f"Leaf {leaf_idx}: partial c1_lo/c1_hi specification")
        c1_lo_fr = parse_rational_strict(leaf["c1_lo"], f"leaf[{leaf_idx}].c1_lo") if "c1_lo" in leaf else Fraction(0)
        c1_hi_fr = parse_rational_strict(leaf["c1_hi"], f"leaf[{leaf_idx}].c1_hi") if "c1_hi" in leaf else Fraction(1)
        require(c1_lo_fr <= c1_hi_fr, f"Leaf {leaf_idx}: c1_lo > c1_hi")

    alp_c1_fr = Fraction(alp_c1_f)
    bet_c1_fr = Fraction(bet_c1_f)

    rlt_cuts = parse_and_validate_rlt_cuts(leaf, leaf_idx, n)
    tri_cuts = parse_and_validate_tri_cuts(leaf, leaf_idx, n)
    wb_tri_cuts = parse_and_validate_wb_tri_cuts(leaf, leaf_idx, n)
    wb_rlt_cuts = parse_and_validate_wb_rlt_cuts(leaf, leaf_idx, n)
    bnd_rlt_cuts, bnd_rlt_cost = parse_and_validate_boundary_rlt_cuts(leaf, leaf_idx, n)
    k5_cuts = parse_and_validate_k5_cuts(leaf, leaf_idx, n)
    wb_k5_cuts = parse_and_validate_wb_k5_cuts(leaf, leaf_idx, n)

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

    if c1_active:
        Q_cos = 1 << 40
        pi_mid = (pi_lo + pi_hi) / 2
        pi_rad = (pi_hi - pi_lo) / 2
        wc1_num = [0] * m
        max_cos_err = Fraction(0)
        for i in range(m):
            x_i = Fraction(2 * i + 1 - n, n)
            theta_mid = pi_mid * x_i
            c_lo, c_hi = certified_cos_fraction(theta_mid, n_terms=18)
            c_lo -= pi_rad
            c_hi += pi_rad
            c_mid = (c_lo + c_hi) / 2
            q_int = (c_mid.numerator * Q_cos + c_mid.denominator // 2) // c_mid.denominator
            wc1_num[i] = q_int
            err_i = max(abs(Fraction(q_int, Q_cos) - c_lo), abs(c_hi - Fraction(q_int, Q_cos)))
            if err_i > max_cos_err:
                max_cos_err = err_i
        err_L_c1 = Fraction(m + 1, n) * max_cos_err
        cos_round_cost = (4 * alp_c1_fr + abs(bet_c1_fr)) * err_L_c1
    else:
        Q_cos = 1
        wc1_num = [0] * m
        cos_round_cost = Fraction(0)

    Q_bess = 1 << 60
    exact_bess_lo = Fraction(4, 1) / (pi_hi * pi_hi * (n ** 3))
    bess_num_q = (exact_bess_lo.numerator * Q_bess) // exact_bess_lo.denominator
    require(Fraction(bess_num_q, Q_bess) <= exact_bess_lo, "Conservative Bessel matrix bound failed")

    w_frs = (
        [c[6] for c in tri_cuts]
        + [c[4] for c in rlt_cuts]
        + [c[6] for c in wb_tri_cuts]
        + [c[4] for c in wb_rlt_cuts]
        + [c[3] for c in bnd_rlt_cuts]
        + [c[2] for c in k5_cuts]
        + [c[4] for c in wb_k5_cuts]
    )
    all_frs = mu_fr + lam_fr + nu_fr + w_frs + [alp_fr, bet_fr, alp_c1_fr, bet_c1_fr, g0_fr, g1_fr, g2_fr, s0_fr, s1_fr]
    dens = [fr.denominator for fr in all_frs]
    dens.append(alp_fr.denominator * Q_bess)
    dens.append(bet_fr.denominator)
    if c1_active:
        dens.append(alp_c1_fr.denominator * (Q_cos ** 2))
        dens.append(bet_c1_fr.denominator * Q_cos)
    require(len(dens) > 0 and all(den > 0 for den in dens), "Internal denominator scale check failed")
    P2 = 4 * math.lcm(*dens)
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

    if c1_active:
        alp_c1_ww_scale = alp_c1_fr.numerator * (S // (alp_c1_fr.denominator * (n * n) * (Q_cos * Q_cos)))
        alp_c1_bess_i = alp_c1_fr.numerator * (S // (alp_c1_fr.denominator * (n ** 3)))
        bet_c1_w_scale = bet_c1_fr.numerator * (S // (bet_c1_fr.denominator * n * Q_cos))
    else:
        alp_c1_ww_scale = 0
        alp_c1_bess_i = 0
        bet_c1_w_scale = 0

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

    # 1. Exact integer RLT cuts: 1 + si*z_i + sj*z_j + (si*sj)*z_i*z_j >= 0
    rlt_cost = Fraction(0)
    for i, j, si, sj, w_fr in rlt_cuts:
        rlt_cost += w_fr
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal rlt_cut w/2 divisibility failed")
        half_w = wi // 2
        M_int[0][i + 2] -= si * half_w
        M_int[i + 2][0] -= si * half_w
        M_int[0][j + 2] -= sj * half_w
        M_int[j + 2][0] -= sj * half_w
        d_ij = (si * sj) * half_w
        M_int[i + 2][j + 2] -= d_ij
        M_int[j + 2][i + 2] -= d_ij

    # 2. Exact integer 3-point metric triangle cuts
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

    # 3. Exact integer wrapped-boundary (z0 + sb*zn) triangle cuts
    wb_tri_cost = Fraction(0)
    for sb, i, j, sbi, sbj, sij, w_fr in wb_tri_cuts:
        wb_tri_cost += w_fr
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal wb_tri_cut w/2 divisibility failed")
        half_w = wi // 2
        for a, b, sgn in ((0, i, sbi), (n, i, sbi * sb), (0, j, sbj), (n, j, sbj * sb), (i, j, sij)):
            delta_ab = sgn * half_w
            M_int[a + 2][b + 2] -= delta_ab
            M_int[b + 2][a + 2] -= delta_ab

    # 4. Exact integer wrapped-boundary RLT cuts
    wb_rlt_cost = Fraction(0)
    for sb, i, s1, s2, w_fr in wb_rlt_cuts:
        wb_rlt_cost += w_fr
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal wb_rlt_cut w/2 divisibility failed")
        half_w = wi // 2
        M_int[0][2] -= s1 * half_w
        M_int[2][0] -= s1 * half_w
        M_int[0][n + 2] -= (s1 * sb) * half_w
        M_int[n + 2][0] -= (s1 * sb) * half_w
        M_int[0][i + 2] -= s2 * half_w
        M_int[i + 2][0] -= s2 * half_w
        s12 = s1 * s2
        M_int[2][i + 2] -= s12 * half_w
        M_int[i + 2][2] -= s12 * half_w
        M_int[n + 2][i + 2] -= (s12 * sb) * half_w
        M_int[i + 2][n + 2] -= (s12 * sb) * half_w

    # 5. Exact integer boundary RLT cuts (|U_{0,n}| <= 1/6, |U_{0,i}|, |U_{i,n}| <= 1/2)
    for a_c, b_c, sg_c, w_fr in bnd_rlt_cuts:
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal bnd_rlt_cut w/2 divisibility failed")
        half_w = wi // 2
        delta_ab = sg_c * half_w
        M_int[a_c + 2][b_c + 2] -= delta_ab
        M_int[b_c + 2][a_c + 2] -= delta_ab

    # 6. Exact integer K5 pentagonal cuts: 2 + sum_{0 <= p < q <= 4} b_p b_q z_{v_p} z_{v_q} >= 0
    k5_cost = Fraction(0)
    for vs, bs, w_fr in k5_cuts:
        k5_cost += 2 * w_fr
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal k5_cut w/2 divisibility failed")
        half_w = wi // 2
        for p_idx in range(5):
            vp = vs[p_idx]
            bp = bs[p_idx]
            for q_idx in range(p_idx + 1, 5):
                vq = vs[q_idx]
                delta_ab = (bp * bs[q_idx]) * half_w
                M_int[vp + 2][vq + 2] -= delta_ab
                M_int[vq + 2][vp + 2] -= delta_ab

    # 7. Exact integer wrapped-boundary K5 pentagonal cuts:
    #    2 + sum_{p=1}^4 bw*b_p*(U_{0,v_p} + sb*U_{n,v_p}) + sum_{1<=p<q<=4} b_p*b_q*U_{v_p,v_q} >= 0
    wb_k5_cost = Fraction(0)
    for sb, vs, bw, bs, w_fr in wb_k5_cuts:
        wb_k5_cost += 2 * w_fr
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal wb_k5_cut w/2 divisibility failed")
        half_w = wi // 2
        for p_idx in range(4):
            vp = vs[p_idx]
            bp = bs[p_idx]
            d0 = (bw * bp) * half_w
            M_int[2][vp + 2] -= d0
            M_int[vp + 2][2] -= d0
            dn = (bw * bp * sb) * half_w
            M_int[n + 2][vp + 2] -= dn
            M_int[vp + 2][n + 2] -= dn
            for q_idx in range(p_idx + 1, 4):
                vq = vs[q_idx]
                dpq = (bp * bs[q_idx]) * half_w
                M_int[vp + 2][vq + 2] -= dpq
                M_int[vq + 2][vp + 2] -= dpq

    pd_method, rel_fl7 = vb.exact_int_prove_pd(
        M_int,
        S,
        f"leaf[{leaf_idx}] (n={n}, wbt={len(wb_tri_cuts)}, tri={len(tri_cuts)}, "
        f"rlt={len(rlt_cuts)}, wbr={len(wb_rlt_cuts)}, bnd={len(bnd_rlt_cuts)}, "
        f"k5={len(k5_cuts)}, wbk5={len(wb_k5_cuts)})",
    )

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
    var_c1 = Fraction(1, n * n) if c1_active else Fraction(0)
    base_fr = (
        tr_WC
        - g0_fr
        - g2_fr / 12
        - lam_cost
        - alp_fr * var_hi
        - alp_c1_fr * var_c1
        - tri_cost
        - rlt_cost
        - wb_tri_cost
        - wb_rlt_cost
        - bnd_rlt_cost
        - k5_cost
        - wb_k5_cost
        - cos_round_cost
    )

    if c1_active:
        corner_vals = []
        for hc in (h_lo_fr, h_hi_fr):
            for cc in (c1_lo_fr, c1_hi_fr):
                val_c = (base_fr - alp_fr * hc * hc + bet_fr * hc - alp_c1_fr * cc * cc + bet_c1_fr * cc) / (4 * N_pos)
                corner_vals.append(val_c)
        cert_fr = min(corner_vals)
        for cc in (c1_lo_fr, c1_hi_fr):
            for step in (1, 2, 3, 4, 5):
                h_int_fr = h_lo_fr + (h_hi_fr - h_lo_fr) * Fraction(step, 6)
                val_int = (
                    base_fr - alp_fr * h_int_fr * h_int_fr + bet_fr * h_int_fr - alp_c1_fr * cc * cc + bet_c1_fr * cc
                ) / (4 * N_pos)
                require(val_int >= cert_fr, f"Leaf {leaf_idx}: interior concavity violation at h={h_int_fr}, c1={cc}")
    else:
        lb_lo_fr = (base_fr - alp_fr * h_lo_fr * h_lo_fr + bet_fr * h_lo_fr) / (4 * N_pos)
        lb_hi_fr = (base_fr - alp_fr * h_hi_fr * h_hi_fr + bet_fr * h_hi_fr) / (4 * N_pos)
        cert_fr = lb_lo_fr if lb_lo_fr <= lb_hi_fr else lb_hi_fr
        for step in (1, 2, 3, 4, 5):
            h_int_fr = h_lo_fr + (h_hi_fr - h_lo_fr) * Fraction(step, 6)
            lb_int_fr = (base_fr - alp_fr * h_int_fr * h_int_fr + bet_fr * h_int_fr) / (4 * N_pos)
            require(lb_int_fr >= cert_fr, f"Leaf {leaf_idx}: interior concavity violation at h={h_int_fr}")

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
        "idx": leaf_idx,
        "n": n,
        "formulation": orig_form,
        "c1_active": c1_active,
        "num_rlt_cuts": len(rlt_cuts),
        "num_tri_cuts": len(tri_cuts),
        "num_wb_tri_cuts": len(wb_tri_cuts),
        "num_wb_rlt_cuts": len(wb_rlt_cuts),
        "num_boundary_rlt_cuts": len(bnd_rlt_cuts),
        "num_k5_cuts": len(k5_cuts),
        "num_wb_k5_cuts": len(wb_k5_cuts),
        "h_lo": str(h_lo_fr),
        "h_hi": str(h_hi_fr),
        "h_lo_fr": h_lo_fr,
        "h_hi_fr": h_hi_fr,
        "c1_lo": str(c1_lo_fr),
        "c1_hi": str(c1_hi_fr),
        "c1_lo_fr": c1_lo_fr,
        "c1_hi_fr": c1_hi_fr,
        "cert_lb": cert_lb,
        "cert_lb_floor12": vb.frac_floor_decimal_str(cert_fr, 12),
        "cert_lb_floor16": vb.frac_floor_decimal_str(cert_fr, 16),
        "cert_exact_fr": cert_fr,
        "pd_method": pd_method,
        "rel_margin_floor7": rel_fl7,
        "cos_round_cost_f": float(cos_round_cost),
    }


def _expect_fail(label: str, mutated_leaf: dict, check_claimed_lb: bool = False) -> None:
    try:
        verify_leaf_c1_rlt_tri(mutated_leaf, 0, check_claimed_lb=check_claimed_lb, warn_c1=False)
    except VerificationError:
        return
    raise RuntimeError(f"Negative control {label} failed to reject!")


def run_negative_controls_c1_rlt_tri(leaf: dict) -> int:
    n = require_strict_int(leaf.get("n"), "negative_control.leaf.n")
    count = 0

    # NC1: Inflated bound
    c1 = copy.deepcopy(leaf)
    ck = "cert_lb_arb_lower" if "cert_lb_arb_lower" in c1 else "cert_lb_float64"
    c1[ck] = float(leaf[ck]) + 1e-7
    _expect_fail("NC1 (inflated bound)", c1, check_claimed_lb=True)
    count += 1

    # NC2: Non-PD
    c2 = copy.deepcopy(leaf)
    c2["lam"][0] = -1.0
    _expect_fail("NC2 (non-PD)", c2)
    count += 1

    # NC3: Invalid tri sign product -1
    c3 = copy.deepcopy(leaf)
    c3["tri_cuts"] = [[1, 2, 3, 1, 1, -1, 1e-3]]
    _expect_fail("NC3 (tri sign -1)", c3)
    count += 1

    # NC4: Illegal boundary tri index i=0
    c4 = copy.deepcopy(leaf)
    c4["tri_cuts"] = [[0, 2, 3, 1, 1, 1, 1e-3]]
    _expect_fail("NC4 (tri boundary i=0)", c4)
    count += 1

    # NC5: Negative tri weight
    c5 = copy.deepcopy(leaf)
    c5["tri_cuts"] = [[1, 2, 3, 1, 1, 1, -1e-4]]
    _expect_fail("NC5 (tri neg weight)", c5)
    count += 1

    # NC6: Illegal boundary RLT index i=0
    c6 = copy.deepcopy(leaf)
    c6["rlt_cuts"] = [[0, 2, 1, 1, 1e-3]]
    _expect_fail("NC6 (RLT boundary i=0)", c6)
    count += 1

    # NC7: Negative RLT weight
    c7 = copy.deepcopy(leaf)
    c7["rlt_cuts"] = [[1, 2, 1, 1, -1e-4]]
    _expect_fail("NC7 (RLT neg weight)", c7)
    count += 1

    # NC8..NC14: wb_tri_cuts adversarial matrix
    c8 = copy.deepcopy(leaf)
    c8["wb_tri_cuts"] = [[1, 1, 2, 1, 1, -1, 1e-3]]
    _expect_fail("NC8/NC_WBT_SIGN (wb_tri sign -1)", c8)
    count += 1

    for nc_name, wbt_item in (
        ("NC_WBT_SB", [0, 1, 2, 1, 1, 1, 1e-3]),
        ("NC_WBT_BND_I", [1, 0, 2, 1, 1, 1, 1e-3]),
        ("NC_WBT_BND_J", [1, 1, n, 1, 1, 1, 1e-3]),
        ("NC_WBT_ORDER", [1, 2, 2, 1, 1, 1, 1e-3]),
        ("NC_WBT_NEGW", [1, 1, 2, 1, 1, 1, -1e-4]),
    ):
        cm = copy.deepcopy(leaf)
        cm["wb_tri_cuts"] = [wbt_item]
        _expect_fail(nc_name, cm)
        count += 1

    # NC_WBT_COST: adding a large valid wb_tri_cut must reduce certified LB (making original claim fail!)
    cm_cost = copy.deepcopy(leaf)
    existing_wbt = list(cm_cost.get("wb_tri_cuts", []))
    existing_wbt.append([1, 1, 2, 1, 1, 1, 1.0])
    cm_cost["wb_tri_cuts"] = existing_wbt
    _expect_fail("NC_WBT_COST (cost deduction)", cm_cost, check_claimed_lb=True)
    count += 1

    # NC9 + wb_rlt_cuts adversarial matrix
    c9 = copy.deepcopy(leaf)
    c9["wb_rlt_cuts"] = [[1, 0, 1, 1, 1e-3]]
    _expect_fail("NC9/NC_WBR_BND_0 (wb_rlt i=0)", c9)
    count += 1

    for nc_name, wbr_item in (
        ("NC_WBR_BND_N", [1, n, 1, 1, 1e-3]),
        ("NC_WBR_SB", [2, 1, 1, 1, 1e-3]),
        ("NC_WBR_SIGN", [1, 1, 0, 1, 1e-3]),
        ("NC_WBR_NEGW", [1, 1, 1, 1, -1e-4]),
    ):
        cm = copy.deepcopy(leaf)
        cm["wb_rlt_cuts"] = [wbr_item]
        _expect_fail(nc_name, cm)
        count += 1

    # boundary_rlt_cuts adversarial matrix
    for nc_name, bnd_item in (
        ("NC_BND_INT", [1, 2, 1, 1e-3]),
        ("NC_BND_DIAG", [0, 0, 1, 1e-3]),
        ("NC_BND_SWAP", [n, 0, 1, 1e-3]),
        ("NC_BND_SIGN", [0, n, 0, 1e-3]),
        ("NC_BND_NEGW", [0, n, 1, -1e-4]),
    ):
        cm = copy.deepcopy(leaf)
        cm["boundary_rlt_cuts"] = [bnd_item]
        _expect_fail(nc_name, cm)
        count += 1

    # k5_cuts adversarial matrix
    for nc_name, k5_item in (
        ("NC_K5_BND_0", [0, 1, 2, 3, 4, 1, 1, 1, 1, 1, 1e-3]),
        ("NC_K5_BND_N", [1, 2, 3, 4, n, 1, 1, 1, 1, 1, 1e-3]),
        ("NC_K5_DUP", [1, 2, 2, 3, 4, 1, 1, 1, 1, 1, 1e-3]),
        ("NC_K5_SIGN", [1, 2, 3, 4, 5, 1, 1, 1, 1, 0, 1e-3]),
        ("NC_K5_NEGW", [1, 2, 3, 4, 5, 1, 1, 1, 1, 1, -1e-4]),
        ("NC_K5_LEN", [1, 2, 3, 4, 5, 1, 1, 1, 1, 1]),
    ):
        cm = copy.deepcopy(leaf)
        cm["k5_cuts"] = [k5_item]
        _expect_fail(nc_name, cm)
        count += 1

    # wb_k5_cuts adversarial matrix (20 cases)
    for nc_name, wbk5_item in (
        ("NC_WBK5_SB_0", [0, 1, 2, 3, 4, 1, 1, 1, 1, 1, 1e-3]),
        ("NC_WBK5_SB_2", [2, 1, 2, 3, 4, 1, 1, 1, 1, 1, 1e-3]),
        ("NC_WBK5_BND_0", [1, 0, 2, 3, 4, 1, 1, 1, 1, 1, 1e-3]),
        ("NC_WBK5_BND_N", [1, 1, 2, 3, n, 1, 1, 1, 1, 1, 1e-3]),
        ("NC_WBK5_DUP", [1, 1, 2, 2, 4, 1, 1, 1, 1, 1, 1e-3]),
        ("NC_WBK5_ORDER", [1, 1, 3, 2, 4, 1, 1, 1, 1, 1, 1e-3]),
        ("NC_WBK5_BW_0", [1, 1, 2, 3, 4, 0, 1, 1, 1, 1, 1e-3]),
        ("NC_WBK5_BP_0", [1, 1, 2, 3, 4, 1, 1, 1, 1, 0, 1e-3]),
        ("NC_WBK5_BP_2", [1, 1, 2, 3, 4, 1, 2, 1, 1, 1, 1e-3]),
        ("NC_WBK5_NEGW", [1, 1, 2, 3, 4, 1, 1, 1, 1, 1, -1e-4]),
        ("NC_WBK5_NEGW_STR", [1, 1, 2, 3, 4, 1, 1, 1, 1, 1, "-1/1000"]),
        ("NC_WBK5_LEN", [1, 1, 2, 3, 4, 1, 1, 1, 1, 1]),
        ("NC_WBK5_BOOL_SB", [True, 1, 2, 3, 4, 1, 1, 1, 1, 1, 1e-3]),
        ("NC_WBK5_BOOL_V", [1, True, 2, 3, 4, 1, 1, 1, 1, 1, 1e-3]),
        ("NC_WBK5_BOOL_BW", [1, 1, 2, 3, 4, True, 1, 1, 1, 1, 1e-3]),
        ("NC_WBK5_BOOL_BP", [1, 1, 2, 3, 4, 1, True, 1, 1, 1, 1e-3]),
        ("NC_WBK5_BOOL_W", [1, 1, 2, 3, 4, 1, 1, 1, 1, 1, True]),
        ("NC_WBK5_FLOAT_V", [1, 1.0, 2, 3, 4, 1, 1, 1, 1, 1, 1e-3]),
    ):
        cm = copy.deepcopy(leaf)
        cm["wb_k5_cuts"] = [wbk5_item]
        _expect_fail(nc_name, cm)
        count += 1

    cm_wbk5_cost = copy.deepcopy(leaf)
    existing_wbk5 = list(cm_wbk5_cost.get("wb_k5_cuts", []))
    existing_wbk5.append([1, 1, 2, 3, 4, 1, 1, 1, 1, 1, 1.0])
    cm_wbk5_cost["wb_k5_cuts"] = existing_wbk5
    _expect_fail("NC_WBK5_COST (cost deduction)", cm_wbk5_cost, check_claimed_lb=True)
    count += 1

    cm_wbk5_ctr = copy.deepcopy(leaf)
    cm_wbk5_ctr["wb_k5_cuts"] = {"bad": 1}
    _expect_fail("NC_WBK5_CONTAINER", cm_wbk5_ctr)
    count += 1

    # Unknown cut key & bool-in-cut-index fail-closed checks
    cm_unk = copy.deepcopy(leaf)
    cm_unk["unknown_cuts"] = [[1, 2, 1e-3]]
    _expect_fail("NC_UNKNOWN_CUT", cm_unk)
    count += 1

    for nc_name, bad_cut_key in (
        ("NC_UNKNOWN_CUT_FAKE", "wb_k5_cuts_fake"),
        ("NC_UNKNOWN_CUT_V2", "tri_cuts_v2"),
        ("NC_UNKNOWN_CUT_MID", "magic_cut_test"),
        ("NC_UNKNOWN_CUT_EXTRA", "cuts_extra"),
    ):
        cm_bad_key = copy.deepcopy(leaf)
        cm_bad_key[bad_cut_key] = []
        _expect_fail(nc_name, cm_bad_key)
        count += 1

    cm_bool = copy.deepcopy(leaf)
    cm_bool["rlt_cuts"] = [[True, 2, 1, 1, 1e-3]]
    _expect_fail("NC_BOOL_CUT", cm_bool)
    count += 1

    print(
        f"Negative controls: ALL {count} PASSED "
        "(inflated, non-PD, tri, rlt, wb_tri, wb_rlt, boundary_rlt, k5, wb_k5, unknown-cut, and bool-type tampering)."
    )
    return count


def main() -> None:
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
    print(
        f"Grid & Cuts       : n={res['n']}, rlt={res['num_rlt_cuts']}, tri={res['num_tri_cuts']}, "
        f"wb_tri={res['num_wb_tri_cuts']}, wb_rlt={res['num_wb_rlt_cuts']}, "
        f"bnd_rlt={res['num_boundary_rlt_cuts']}, k5={res['num_k5_cuts']}, wb_k5={res['num_wb_k5_cuts']}, "
        f"h=[{res['h_lo']},{res['h_hi']}], c1=[{res['c1_lo']},{res['c1_hi']}]"
    )
    print(f"PD proof method   : {res['pd_method']} (rel_margin >= {res['rel_margin_floor7']}, cos_err_cost={res['cos_round_cost_f']:.2e})")
    print(f"Strict 12-dec LB  : c* >= {res['cert_lb_floor12']}")
    print(f"Strict 16-dec LB  : c* >= {res['cert_lb_floor16']}")
    print(f"Elapsed           : {time.time() - t0:.2f}s")
    if args.negative_controls:
        run_negative_controls_c1_rlt_tri(data)


if __name__ == "__main__":
    main()
