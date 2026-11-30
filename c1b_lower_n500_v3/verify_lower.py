#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Python Exact-Integer/Fraction Verifier for Erdős #36 (C_1b)
Pure-h Lower Bound Certificates (`lb/verify_lower_pure_h.py`).

Zero third-party dependencies (Python 3 stdlib only), zero assert statements,
safe under `python -O -I` from any working directory.

Supported formulations (all strictly c1-free: alpha_c1 == 0, beta_c1 == 0):
  1. "exact_u_n3" (legacy base 1D Bessel without cuts — rejects ANY *_cut/*_cuts key)
  2. "exact_u_random_offset_1d_bessel_metric_triangle" (legacy 1D Bessel + tri_cuts ONLY)
  3. "exact_u_random_offset_1d_bessel_wrapped_v2" (pure-h Track A + sound cut families:
       tri_cuts, boundary_rlt_cuts, wb_tri_cuts, k5_cuts, wb_k5_cuts, rlt_cuts, wb_rlt_cuts)
  4. "exact_u_random_offset_1d_bessel_wrapped_v3" (v2 + delta_bnd_cuts [Spin A] + k7_cuts)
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

sys.dont_write_bytecode = True


class VerificationError(RuntimeError):
    """Explicit runtime verification failure (never stripped under python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def require_finite_float(val: object, name: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise VerificationError(f"{name} is not a real number: {type(val).__name__}")
    f = float(val)
    if not math.isfinite(f):
        raise VerificationError(f"{name} is not finite: {val}")
    return f


def require_strict_int(val: object, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise VerificationError(f"{name} is not a strict int: {type(val).__name__}")
    return int(val)


def parse_rational_strict(val: object, name: str) -> Fraction:
    if isinstance(val, bool) or val is None:
        raise VerificationError(f"{name} is invalid rational value: {val!r}")
    try:
        return Fraction(str(val))
    except Exception as exc:
        raise VerificationError(f"{name} failed rational parsing ({val!r}): {exc}") from exc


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


def frac_floor_decimal_str(fr: Fraction, decimals: int = 12) -> str:
    """Return exact downward-truncated decimal string `k / 10^d <= fr` in exact Python int arithmetic."""
    scale = 10 ** decimals
    k = (fr.numerator * scale) // fr.denominator
    require(Fraction(k, scale) <= fr, "Internal Fraction floor invariant failed")
    sign = "-" if k < 0 else ""
    ak = abs(k)
    ip, fp = divmod(ak, scale)
    return f"{sign}{ip}.{fp:0{decimals}d}"


def frac_strict_lower_float(fr: Fraction) -> float:
    """Return an IEEE-754 float rigorously verified `Fraction(f) <= fr` in exact arithmetic."""
    f = float(fr)
    require(math.isfinite(f), f"Non-finite float in frac_strict_lower_float: {f}")
    while Fraction(f) > fr:
        f = math.nextafter(f, -math.inf)
        require(math.isfinite(f), "Underflow in frac_strict_lower_float")
    require(Fraction(f) <= fr, "Internal lower float invariant failed")
    return f


def compute_certified_pi_bounds() -> tuple[Fraction, Fraction]:
    """Self-certify exact rational bounds `pi_lo < pi < pi_hi` (< 1e-50 width) via Machin's alternating series."""
    def arctan_bounds(q: int, pairs: int) -> tuple[Fraction, Fraction]:
        s = Fraction(0)
        q2 = q * q
        p = q
        for k in range(2 * pairs):
            term = Fraction(1, (2 * k + 1) * p)
            s = s + term if (k % 2 == 0) else s - term
            p *= q2
        return s, s + Fraction(1, (4 * pairs + 1) * p)

    a5_lo, a5_hi = arctan_bounds(5, 22)
    a239_lo, a239_hi = arctan_bounds(239, 8)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    require(pi_lo > Fraction(31415926535, 10**10) and pi_hi < Fraction(31415926536, 10**10), "Pi sanity check failed")
    require(pi_lo < pi_hi and (pi_hi - pi_lo) < Fraction(1, 10**50), "Pi precision bound failed")
    return pi_lo, pi_hi


def _pure_float_cholesky(A: list[list[float]]) -> tuple[list[list[float]] | None, int, list[list[float]]]:
    d = len(A)
    L = [[0.0] * d for _ in range(d)]
    for i in range(d):
        row_i = L[i]
        Ai = A[i]
        for j in range(i):
            row_j = L[j]
            s = Ai[j] - sum(map(operator.mul, row_i[:j], row_j[:j]))
            row_i[j] = s / row_j[j]
        s = Ai[i] - sum(map(operator.mul, row_i[:i], row_i[:i]))
        if not (s > 0.0) or not math.isfinite(s):
            return None, i, L
        row_i[i] = math.sqrt(s)
    return L, -1, L


def _exact_fraction_ldlt_pd(M_int: list[list[int]], S: int, label: str) -> str:
    """Complete exact Fraction LDL^T fallback (zero floats, zero false positives/negatives)."""
    d = len(M_int)
    M_f = [[Fraction(M_int[i][j], S) for j in range(d)] for i in range(d)]
    L = [[Fraction(0)] * d for _ in range(d)]
    D = [Fraction(0)] * d
    for i in range(d):
        L[i][i] = Fraction(1)
        for j in range(i):
            s = M_f[i][j]
            for p_idx in range(j):
                s -= L[i][p_idx] * L[j][p_idx] * D[p_idx]
            L[i][j] = s / D[j]
        s = M_f[i][i]
        for p_idx in range(i):
            s -= L[i][p_idx] * L[i][p_idx] * D[p_idx]
        require(s > 0, f"Exact Fraction LDL^T failed on {label} at pivot i={i} (d={s})")
        D[i] = s
    return "exact_fraction_ldlt"


def exact_int_prove_pd(M_int: list[list[int]], S: int, label: str) -> tuple[str, str]:
    """Prove exact symmetric integer matrix M_int = S * M is strictly positive definite
    using ZERO floats in the proof step:
      1. Untrusted pure-Python float Cholesky hint on (M - eps*I) rounded to integer matrix B / Q.
      2. Exact integer proof: E = Q^2 * M_int - S * (B B^T) satisfies strict Gershgorin diagonal
         dominance E[i][i] > sum_{j != i} |E[i][j]| for all i. Since B B^T >= 0 identically and
         E > 0 by Gershgorin, M > 0 strictly.
      3. Fast exact integer non-PD witness v^T M_int v <= 0 when float Cholesky fails; complete
         exact Fraction LDL^T fallback otherwise.
    """
    d = len(M_int)
    inv_S = 1.0 / float(S)
    M_fl = [[M_int[i][j] * inv_S for j in range(d)] for i in range(d)]

    L0, fail_k, Lpart = _pure_float_cholesky(M_fl)
    if L0 is None:
        if fail_k == 0 and M_int[0][0] <= 0:
            raise VerificationError(f"Exact integer PD proof failed on {label}: M[0,0] <= 0")
        if fail_k > 0:
            y = [0.0] * fail_k
            for idx in range(fail_k - 1, -1, -1):
                rhs = -Lpart[fail_k][idx]
                for p_idx in range(idx + 1, fail_k):
                    rhs -= Lpart[p_idx][idx] * y[p_idx]
                y[idx] = rhs / Lpart[idx][idx]
            if all(math.isfinite(val) for val in y):
                Qv = 1 << 40
                v = [round(val * Qv) for val in y] + [Qv] + [0] * (d - fail_k - 1)
                quad = sum(
                    v[i] * sum(map(operator.mul, M_int[i][:fail_k + 1], v[:fail_k + 1]))
                    for i in range(fail_k + 1)
                )
                if quad <= 0:
                    raise VerificationError(
                        f"Exact integer non-PD witness on {label}: v^T M v = {quad} <= 0 at pivot {fail_k}"
                    )
        tag = _exact_fraction_ldlt_pd(M_int, S, label)
        return tag, "0.0000000"

    min_diag = min(M_fl[i][i] for i in range(d))
    L_fl = None
    for eps in (1e-8, 5e-10, 1e-10, 5e-11, 1e-11, 5e-12, 1e-12, 5e-13, 1e-13, 1e-14):
        if eps >= 0.5 * min_diag:
            continue
        A = [row[:] for row in M_fl]
        for i in range(d):
            A[i][i] -= eps
        cand, _, _ = _pure_float_cholesky(A)
        if cand is not None:
            L_fl = cand
            break

    if L_fl is not None:
        Q = 1 << 50
        Q2 = Q * Q
        B_int = [[round(L_fl[i][j] * Q) for j in range(i + 1)] for i in range(d)]
        diag_e = [Q2 * M_int[i][i] - S * sum(map(operator.mul, B_int[i], B_int[i])) for i in range(d)]
        if all(e > 0 for e in diag_e):
            off = [0] * d
            for i in range(d):
                Bi = B_int[i]
                Mi = M_int[i]
                klen = i + 1
                for j in range(i + 1, d):
                    bb_ij = sum(map(operator.mul, Bi, B_int[j][:klen]))
                    val = abs(Q2 * Mi[j] - S * bb_ij)
                    off[i] += val
                    off[j] += val
            if all(diag_e[i] > off[i] for i in range(d)):
                min_rel_fr = min(Fraction(diag_e[i] - off[i], diag_e[i]) for i in range(d))
                rel_fl7 = frac_floor_decimal_str(min_rel_fr, 7)
                require(Fraction(rel_fl7) <= min_rel_fr and min_rel_fr > 0, "Internal exact-int margin invariant failed")
                return "exact_int_cholesky_gershgorin", rel_fl7

    tag = _exact_fraction_ldlt_pd(M_int, S, label)
    return tag, "0.0000000"


FORMULATION_ALLOWED_CUTS: dict[str, frozenset[str]] = {
    "exact_u_n3": frozenset(),
    "exact_u_random_offset_1d_bessel_metric_triangle": frozenset({"tri_cuts"}),
    "exact_u_random_offset_1d_bessel_cuts": frozenset(
        {
            "tri_cuts",
            "boundary_rlt_cuts",
            "wb_tri_cuts",
            "k5_cuts",
            "rlt_cuts",
            "wb_rlt_cuts",
        }
    ),
    "exact_u_random_offset_1d_bessel_wrapped_v2": frozenset(
        {
            "tri_cuts",
            "boundary_rlt_cuts",
            "wb_tri_cuts",
            "k5_cuts",
            "wb_k5_cuts",
            "rlt_cuts",
            "wb_rlt_cuts",
        }
    ),
    "exact_u_random_offset_1d_bessel_wrapped_v3": frozenset(
        {
            "tri_cuts",
            "boundary_rlt_cuts",
            "wb_tri_cuts",
            "k5_cuts",
            "wb_k5_cuts",
            "rlt_cuts",
            "wb_rlt_cuts",
            "delta_bnd_cuts",
            "k7_cuts",
            "wb_k7_cuts",
            "k9_cuts",
        }
    ),
}


ALLOWED_LEAF_META_KEYS: frozenset[str] = frozenset(
    {
        "alpha",
        "alpha_c1",
        "bessel_const_num",
        "bessel_formula",
        "beta",
        "beta_c1",
        "cert_lb_arb_lower",
        "cert_lb_float64",
        "cert_lb_floor16",
        "cert_lb_raw_float64",
        "description",
        "elapsed_s",
        "formulation",
        "gamma0",
        "gamma1",
        "gamma2",
        "h_hi",
        "h_lo",
        "lam",
        "lb_at_h_hi",
        "lb_at_h_lo",
        "min_eig_full",
        "min_eig_pre_repair",
        "mu",
        "n",
        "note",
        "nu",
        "s0",
        "s1",
        "solver_backend",
    }
)


def reject_unknown_or_disallowed_cut_keys(leaf: dict, leaf_idx: int, orig_form: str) -> None:
    """Fail closed if a leaf carries any unknown metadata key, disallowed cut key, or any key containing 'cut' not in allowed."""
    allowed = FORMULATION_ALLOWED_CUTS[orig_form]
    for key in leaf:
        if key in allowed or key in ALLOWED_LEAF_META_KEYS:
            continue
        kl = str(key).lower()
        if "cut" in kl:
            raise VerificationError(
                f"Leaf {leaf_idx}: cut key {key!r} is disallowed/unsupported under formulation {orig_form!r} "
                f"(allowed: {sorted(allowed)})"
            )
        raise VerificationError(
            f"Leaf {leaf_idx}: unknown leaf key {key!r} (not in ALLOWED_LEAF_META_KEYS)"
        )


def _parse_and_validate_base_fields(leaf: dict, leaf_idx: int) -> dict:
    require(isinstance(leaf, dict), f"Leaf {leaf_idx} is not a JSON object")
    orig_form = leaf.get("formulation")
    require(
        isinstance(orig_form, str) and orig_form in FORMULATION_ALLOWED_CUTS,
        f"Leaf {leaf_idx}: unexpected formulation {orig_form!r}",
    )
    reject_unknown_or_disallowed_cut_keys(leaf, leaf_idx, orig_form)

    # Pure-h invariant: reject any non-zero c1 terms
    if "alpha_c1" in leaf and leaf["alpha_c1"] is not None:
        ac1 = require_finite_float(leaf["alpha_c1"], f"leaf[{leaf_idx}].alpha_c1")
        require(ac1 == 0.0, f"Leaf {leaf_idx}: non-zero alpha_c1={ac1} forbidden in pure-h formulation {orig_form!r}")
    if "beta_c1" in leaf and leaf["beta_c1"] is not None:
        bc1 = require_finite_float(leaf["beta_c1"], f"leaf[{leaf_idx}].beta_c1")
        require(bc1 == 0.0, f"Leaf {leaf_idx}: non-zero beta_c1={bc1} forbidden in pure-h formulation {orig_form!r}")

    n = require_strict_int(leaf.get("n"), f"leaf[{leaf_idx}].n")
    require(n >= 2, f"Leaf {leaf_idx}: n={n} < 2 (disjoint edge bins require n >= 2)")
    m = n + 1

    require("h_lo" in leaf and "h_hi" in leaf, f"Leaf {leaf_idx} missing h_lo/h_hi")
    h_lo_fr = parse_rational_strict(leaf["h_lo"], f"leaf[{leaf_idx}].h_lo")
    h_hi_fr = parse_rational_strict(leaf["h_hi"], f"leaf[{leaf_idx}].h_hi")
    require(h_lo_fr >= Fraction(0), f"Leaf {leaf_idx}: negative h_lo={h_lo_fr}")
    require(h_hi_fr <= Fraction(1), f"Leaf {leaf_idx}: h_hi={h_hi_fr} > 1")
    require(h_hi_fr > h_lo_fr, f"Leaf {leaf_idx}: non-positive width [{h_lo_fr}, {h_hi_fr}]")

    require("bessel_const_num" in leaf, f"Leaf {leaf_idx}: missing bessel_const_num")
    bcn = require_strict_int(leaf["bessel_const_num"], f"leaf[{leaf_idx}].bessel_const_num")
    require(bcn == 4, f"Leaf {leaf_idx}: wrong Bessel constant numerator {bcn} (expected 4)")

    mu_raw = leaf.get("mu")
    lam_raw = leaf.get("lam")
    nu_raw = leaf.get("nu")
    require(isinstance(mu_raw, list) and len(mu_raw) == 2 * n + 1, f"Leaf {leaf_idx} mu length mismatch")
    require(isinstance(lam_raw, list) and len(lam_raw) == m, f"Leaf {leaf_idx} lam length mismatch")
    require(isinstance(nu_raw, list) and len(nu_raw) == m, f"Leaf {leaf_idx} nu length mismatch")

    mu = [require_finite_float(x, f"leaf[{leaf_idx}].mu[{i}]") for i, x in enumerate(mu_raw)]
    lam = [require_finite_float(x, f"leaf[{leaf_idx}].lam[{i}]") for i, x in enumerate(lam_raw)]
    nu = [require_finite_float(x, f"leaf[{leaf_idx}].nu[{i}]") for i, x in enumerate(nu_raw)]
    alpha = require_finite_float(leaf.get("alpha"), f"leaf[{leaf_idx}].alpha")
    beta = require_finite_float(leaf.get("beta"), f"leaf[{leaf_idx}].beta")
    gamma0 = require_finite_float(leaf.get("gamma0"), f"leaf[{leaf_idx}].gamma0")
    gamma1 = require_finite_float(leaf.get("gamma1"), f"leaf[{leaf_idx}].gamma1")
    gamma2 = require_finite_float(leaf.get("gamma2"), f"leaf[{leaf_idx}].gamma2")
    s0 = require_finite_float(leaf.get("s0"), f"leaf[{leaf_idx}].s0")
    s1 = require_finite_float(leaf.get("s1"), f"leaf[{leaf_idx}].s1")

    require(alpha >= 0.0, f"Leaf {leaf_idx}: concavity requires alpha >= 0, got {alpha}")
    for i, lv in enumerate(lam):
        require(lv >= 0.0, f"Leaf {leaf_idx}: lam[{i}] = {lv} < 0")

    return {
        "n": n, "m": m, "form": orig_form,
        "h_lo_str": str(leaf["h_lo"]), "h_hi_str": str(leaf["h_hi"]),
        "h_lo_fr": h_lo_fr, "h_hi_fr": h_hi_fr,
        "mu": mu, "lam": lam, "nu": nu,
        "alpha": alpha, "beta": beta,
        "gamma0": gamma0, "gamma1": gamma1, "gamma2": gamma2,
        "s0": s0, "s1": s1,
    }


def parse_and_validate_tri_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[int, int, int, int, int, int, Fraction]]:
    raw = leaf.get("tri_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: tri_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 7, f"Leaf {leaf_idx} tri_cuts[{c_idx}]: expected 7-element list")
        i = require_strict_int(item[0], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].i")
        j = require_strict_int(item[1], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].j")
        k = require_strict_int(item[2], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].k")
        require(1 <= i < j < k <= n - 1, f"Leaf {leaf_idx} tri_cuts[{c_idx}]: indices ({i},{j},{k}) must satisfy 1 <= i < j < k <= {n - 1}")
        sij = require_strict_int(item[3], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].sij")
        sjk = require_strict_int(item[4], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].sjk")
        sik = require_strict_int(item[5], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].sik")
        require(sij in (-1, 1) and sjk in (-1, 1) and sik in (-1, 1), f"Leaf {leaf_idx} tri_cuts[{c_idx}]: signs must be in {{-1,+1}}")
        require(sij * sjk * sik == 1, f"Leaf {leaf_idx} tri_cuts[{c_idx}]: invalid sign product {sij * sjk * sik} (must be +1)")
        w_fr = parse_nonneg_weight(item[6], f"leaf[{leaf_idx}].tri_cuts[{c_idx}].w")
        cuts.append((i, j, k, sij, sjk, sik, w_fr))
    return cuts


def parse_and_validate_boundary_rlt_cuts(leaf: dict, leaf_idx: int, n: int) -> tuple[list[tuple[int, int, int, Fraction]], Fraction]:
    """Parse boundary_rlt_cuts: [a, b, sgn, w] for |U_{0,n}| <= 1/6 and |U_{0,i}|, |U_{i,n}| <= 1/2."""
    raw = leaf.get("boundary_rlt_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: boundary_rlt_cuts must be a list")
    cuts = []
    bnd_cost = Fraction(0)
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 4, f"Leaf {leaf_idx} boundary_rlt_cuts[{c_idx}]: expected 4-element list")
        a = require_strict_int(item[0], f"leaf[{leaf_idx}].boundary_rlt_cuts[{c_idx}].a")
        b = require_strict_int(item[1], f"leaf[{leaf_idx}].boundary_rlt_cuts[{c_idx}].b")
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
        require(1 <= i < j <= n - 1, f"Leaf {leaf_idx} wb_tri_cuts[{c_idx}]: indices ({i},{j}) must satisfy 1 <= i < j <= {n - 1}")
        sbi = require_strict_int(item[3], f"leaf[{leaf_idx}].wb_tri_cuts[{c_idx}].sbi")
        sbj = require_strict_int(item[4], f"leaf[{leaf_idx}].wb_tri_cuts[{c_idx}].sbj")
        sij = require_strict_int(item[5], f"leaf[{leaf_idx}].wb_tri_cuts[{c_idx}].sij")
        require(sbi in (-1, 1) and sbj in (-1, 1) and sij in (-1, 1), f"Leaf {leaf_idx} wb_tri_cuts[{c_idx}]: signs must be in {{-1,+1}}")
        require(sbi * sbj * sij == 1, f"Leaf {leaf_idx} wb_tri_cuts[{c_idx}]: invalid sign product {sbi * sbj * sij} (must be +1)")
        w_fr = parse_nonneg_weight(item[6], f"leaf[{leaf_idx}].wb_tri_cuts[{c_idx}].w")
        cuts.append((sb, i, j, sbi, sbj, sij, w_fr))
    return cuts


def parse_and_validate_k5_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[tuple[int, int, int, int, int], tuple[int, int, int, int, int], Fraction]]:
    """Parse K5 pentagonal cut-polytope facets: [v0, v1, v2, v3, v4, b0, b1, b2, b3, b4, w]. Cost: 2 * w."""
    raw = leaf.get("k5_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: k5_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 11, f"Leaf {leaf_idx} k5_cuts[{c_idx}]: expected 11-element list")
        vs = tuple(require_strict_int(item[p], f"leaf[{leaf_idx}].k5_cuts[{c_idx}].v{p}") for p in range(5))
        require(
            1 <= vs[0] < vs[1] < vs[2] < vs[3] < vs[4] <= n - 1,
            f"Leaf {leaf_idx} k5_cuts[{c_idx}]: indices {vs} must satisfy 1 <= v0 < v1 < v2 < v3 < v4 <= {n - 1}",
        )
        bs = tuple(require_strict_int(item[5 + p], f"leaf[{leaf_idx}].k5_cuts[{c_idx}].b{p}") for p in range(5))
        require(all(b in (-1, 1) for b in bs), f"Leaf {leaf_idx} k5_cuts[{c_idx}]: signs {bs} must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[10], f"leaf[{leaf_idx}].k5_cuts[{c_idx}].w")
        cuts.append((vs, bs, w_fr))
    return cuts


def parse_and_validate_wb_k5_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[int, tuple[int, int, int, int], int, tuple[int, int, int, int], Fraction]]:
    """Parse wrapped-boundary K5 facets: [sb, v1, v2, v3, v4, bw, b1, b2, b3, b4, w]. Cost: 2 * w."""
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
            f"Leaf {leaf_idx} wb_k5_cuts[{c_idx}]: indices {vs} must satisfy 1 <= v1 < v2 < v3 < v4 <= {n - 1}",
        )
        bw = require_strict_int(item[5], f"leaf[{leaf_idx}].wb_k5_cuts[{c_idx}].bw")
        require(bw in (-1, 1), f"Leaf {leaf_idx} wb_k5_cuts[{c_idx}]: bw={bw} must be in {{-1,+1}}")
        bs = tuple(require_strict_int(item[6 + p], f"leaf[{leaf_idx}].wb_k5_cuts[{c_idx}].b{p + 1}") for p in range(4))
        require(all(b in (-1, 1) for b in bs), f"Leaf {leaf_idx} wb_k5_cuts[{c_idx}]: signs {bs} must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[10], f"leaf[{leaf_idx}].wb_k5_cuts[{c_idx}].w")
        cuts.append((sb, vs, bw, bs, w_fr))
    return cuts


def parse_and_validate_rlt_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[int, int, int, int, Fraction]]:
    raw = leaf.get("rlt_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: rlt_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 5, f"Leaf {leaf_idx} rlt_cuts[{c_idx}]: expected 5-element list")
        i = require_strict_int(item[0], f"leaf[{leaf_idx}].rlt_cuts[{c_idx}].i")
        j = require_strict_int(item[1], f"leaf[{leaf_idx}].rlt_cuts[{c_idx}].j")
        require(1 <= i < j <= n - 1, f"Leaf {leaf_idx} rlt_cuts[{c_idx}]: indices ({i},{j}) must satisfy 1 <= i < j <= {n - 1}")
        si = require_strict_int(item[2], f"leaf[{leaf_idx}].rlt_cuts[{c_idx}].si")
        sj = require_strict_int(item[3], f"leaf[{leaf_idx}].rlt_cuts[{c_idx}].sj")
        require(si in (-1, 1) and sj in (-1, 1), f"Leaf {leaf_idx} rlt_cuts[{c_idx}]: signs ({si},{sj}) must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[4], f"leaf[{leaf_idx}].rlt_cuts[{c_idx}].w")
        cuts.append((i, j, si, sj, w_fr))
    return cuts


def parse_and_validate_wb_rlt_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[int, int, int, int, Fraction]]:
    raw = leaf.get("wb_rlt_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: wb_rlt_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 5, f"Leaf {leaf_idx} wb_rlt_cuts[{c_idx}]: expected 5-element list")
        sb = require_strict_int(item[0], f"leaf[{leaf_idx}].wb_rlt_cuts[{c_idx}].sb")
        require(sb in (-1, 1), f"Leaf {leaf_idx} wb_rlt_cuts[{c_idx}]: sb={sb} must be in {{-1,+1}}")
        i = require_strict_int(item[1], f"leaf[{leaf_idx}].wb_rlt_cuts[{c_idx}].i")
        require(1 <= i <= n - 1, f"Leaf {leaf_idx} wb_rlt_cuts[{c_idx}]: index {i} must satisfy 1 <= i <= {n - 1}")
        s1 = require_strict_int(item[2], f"leaf[{leaf_idx}].wb_rlt_cuts[{c_idx}].s1")
        s2 = require_strict_int(item[3], f"leaf[{leaf_idx}].wb_rlt_cuts[{c_idx}].s2")
        require(s1 in (-1, 1) and s2 in (-1, 1), f"Leaf {leaf_idx} wb_rlt_cuts[{c_idx}]: signs must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[4], f"leaf[{leaf_idx}].wb_rlt_cuts[{c_idx}].w")
        cuts.append((sb, i, s1, s2, w_fr))
    return cuts


def parse_and_validate_delta_bnd_cuts(leaf: dict, leaf_idx: int, n: int) -> tuple[list[tuple[int, int, int, int, Fraction]], Fraction]:
    """Parse Spin A delta-coupled boundary RLT cuts: [typ, i, sa, sb, w].
      typ=1: (1/2 - delta + sa*z_0)(1 + sb*z_i) >= 0, 1 <= i <= n-1, cost w/2
      typ=2: (1/2 + delta + sa*z_n)(1 + sb*z_i) >= 0, 1 <= i <= n-1, cost w/2
      typ=3: (1/2 - delta + sa*z_0)(1/2 + delta + sb*z_n) >= 0, i == 0, cost w/6
    """
    raw = leaf.get("delta_bnd_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: delta_bnd_cuts must be a list")
    cuts = []
    db_cost = Fraction(0)
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 5, f"Leaf {leaf_idx} delta_bnd_cuts[{c_idx}]: expected 5-element list")
        typ = require_strict_int(item[0], f"leaf[{leaf_idx}].delta_bnd_cuts[{c_idx}].typ")
        i = require_strict_int(item[1], f"leaf[{leaf_idx}].delta_bnd_cuts[{c_idx}].i")
        sa = require_strict_int(item[2], f"leaf[{leaf_idx}].delta_bnd_cuts[{c_idx}].sa")
        sb = require_strict_int(item[3], f"leaf[{leaf_idx}].delta_bnd_cuts[{c_idx}].sb")
        require(sa in (-1, 1) and sb in (-1, 1), f"Leaf {leaf_idx} delta_bnd_cuts[{c_idx}]: signs ({sa},{sb}) must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[4], f"leaf[{leaf_idx}].delta_bnd_cuts[{c_idx}].w")
        if typ in (1, 2):
            require(1 <= i <= n - 1, f"Leaf {leaf_idx} delta_bnd_cuts[{c_idx}]: typ={typ} requires 1 <= i <= {n - 1}, got {i}")
            db_cost += Fraction(1, 2) * w_fr
        elif typ == 3:
            require(i == 0, f"Leaf {leaf_idx} delta_bnd_cuts[{c_idx}]: typ=3 requires i == 0, got {i}")
            db_cost += Fraction(1, 6) * w_fr
        else:
            raise VerificationError(f"Leaf {leaf_idx} delta_bnd_cuts[{c_idx}]: invalid typ={typ} (expected 1, 2, or 3)")
        cuts.append((typ, i, sa, sb, w_fr))
    return cuts, db_cost


def parse_and_validate_k7_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[tuple[int, ...], tuple[int, ...], Fraction]]:
    """Parse K7 heptagonal cut-polytope facets: [v0..v6, b0..b6, w]. Cost: 3 * w."""
    raw = leaf.get("k7_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: k7_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 15, f"Leaf {leaf_idx} k7_cuts[{c_idx}]: expected 15-element list")
        vs = tuple(require_strict_int(item[p], f"leaf[{leaf_idx}].k7_cuts[{c_idx}].v{p}") for p in range(7))
        require(
            1 <= vs[0] < vs[1] < vs[2] < vs[3] < vs[4] < vs[5] < vs[6] <= n - 1,
            f"Leaf {leaf_idx} k7_cuts[{c_idx}]: indices {vs} must satisfy 1 <= v0 < ... < v6 <= {n - 1}",
        )
        bs = tuple(require_strict_int(item[7 + p], f"leaf[{leaf_idx}].k7_cuts[{c_idx}].b{p}") for p in range(7))
        require(all(b in (-1, 1) for b in bs), f"Leaf {leaf_idx} k7_cuts[{c_idx}]: signs {bs} must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[14], f"leaf[{leaf_idx}].k7_cuts[{c_idx}].w")
        cuts.append((vs, bs, w_fr))
    return cuts


def parse_and_validate_wb_k7_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[int, tuple[int, ...], int, tuple[int, ...], Fraction]]:
    """Parse wrapped-boundary K7 facets: [sb, v1..v6, bw, b1..b6, w]. Cost: 3 * w."""
    raw = leaf.get("wb_k7_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: wb_k7_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 15, f"Leaf {leaf_idx} wb_k7_cuts[{c_idx}]: expected 15-element list")
        sb = require_strict_int(item[0], f"leaf[{leaf_idx}].wb_k7_cuts[{c_idx}].sb")
        require(sb in (-1, 1), f"Leaf {leaf_idx} wb_k7_cuts[{c_idx}]: sb={sb} must be in {{-1,+1}}")
        vs = tuple(require_strict_int(item[1 + p], f"leaf[{leaf_idx}].wb_k7_cuts[{c_idx}].v{p + 1}") for p in range(6))
        require(
            1 <= vs[0] < vs[1] < vs[2] < vs[3] < vs[4] < vs[5] <= n - 1,
            f"Leaf {leaf_idx} wb_k7_cuts[{c_idx}]: indices {vs} must satisfy 1 <= v1 < ... < v6 <= {n - 1}",
        )
        bw = require_strict_int(item[7], f"leaf[{leaf_idx}].wb_k7_cuts[{c_idx}].bw")
        require(bw in (-1, 1), f"Leaf {leaf_idx} wb_k7_cuts[{c_idx}]: bw={bw} must be in {{-1,+1}}")
        bs = tuple(require_strict_int(item[8 + p], f"leaf[{leaf_idx}].wb_k7_cuts[{c_idx}].b{p + 1}") for p in range(6))
        require(all(b in (-1, 1) for b in bs), f"Leaf {leaf_idx} wb_k7_cuts[{c_idx}]: signs {bs} must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[14], f"leaf[{leaf_idx}].wb_k7_cuts[{c_idx}].w")
        cuts.append((sb, vs, bw, bs, w_fr))
    return cuts


def parse_and_validate_k9_cuts(leaf: dict, leaf_idx: int, n: int) -> list[tuple[tuple[int, ...], tuple[int, ...], Fraction]]:
    """Parse K9 nonagonal cut-polytope facets: [v0..v8, b0..b8, w]. Cost: 4 * w."""
    raw = leaf.get("k9_cuts", [])
    require(isinstance(raw, list), f"Leaf {leaf_idx}: k9_cuts must be a list")
    cuts = []
    for c_idx, item in enumerate(raw):
        require(isinstance(item, list) and len(item) == 19, f"Leaf {leaf_idx} k9_cuts[{c_idx}]: expected 19-element list")
        vs = tuple(require_strict_int(item[p], f"leaf[{leaf_idx}].k9_cuts[{c_idx}].v{p}") for p in range(9))
        require(
            1 <= vs[0] < vs[1] < vs[2] < vs[3] < vs[4] < vs[5] < vs[6] < vs[7] < vs[8] <= n - 1,
            f"Leaf {leaf_idx} k9_cuts[{c_idx}]: indices {vs} must satisfy 1 <= v0 < ... < v8 <= {n - 1}",
        )
        bs = tuple(require_strict_int(item[9 + p], f"leaf[{leaf_idx}].k9_cuts[{c_idx}].b{p}") for p in range(9))
        require(all(b in (-1, 1) for b in bs), f"Leaf {leaf_idx} k9_cuts[{c_idx}]: signs {bs} must be in {{-1,+1}}")
        w_fr = parse_nonneg_weight(item[18], f"leaf[{leaf_idx}].k9_cuts[{c_idx}].w")
        cuts.append((vs, bs, w_fr))
    return cuts


def verify_leaf_pure_h(
    leaf: dict,
    leaf_idx: int = 0,
    check_claimed_lb: bool = True,
    pi_bounds: tuple[Fraction, Fraction] | None = None,
) -> dict:
    """Verify one pure-h 1D Bessel leaf in 100% pure Python stdlib exact arithmetic."""
    pi_lo, pi_hi = pi_bounds if pi_bounds is not None else compute_certified_pi_bounds()
    p = _parse_and_validate_base_fields(leaf, leaf_idx)
    n, m = p["n"], p["m"]
    d = m + 2

    tri_cuts = parse_and_validate_tri_cuts(leaf, leaf_idx, n)
    bnd_rlt_cuts, bnd_rlt_cost = parse_and_validate_boundary_rlt_cuts(leaf, leaf_idx, n)
    wb_tri_cuts = parse_and_validate_wb_tri_cuts(leaf, leaf_idx, n)
    k5_cuts = parse_and_validate_k5_cuts(leaf, leaf_idx, n)
    wb_k5_cuts = parse_and_validate_wb_k5_cuts(leaf, leaf_idx, n)
    rlt_cuts = parse_and_validate_rlt_cuts(leaf, leaf_idx, n)
    wb_rlt_cuts = parse_and_validate_wb_rlt_cuts(leaf, leaf_idx, n)
    delta_bnd_cuts, delta_bnd_cost = parse_and_validate_delta_bnd_cuts(leaf, leaf_idx, n)
    k7_cuts = parse_and_validate_k7_cuts(leaf, leaf_idx, n)
    wb_k7_cuts = parse_and_validate_wb_k7_cuts(leaf, leaf_idx, n)
    k9_cuts = parse_and_validate_k9_cuts(leaf, leaf_idx, n)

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

    w_frs = (
        [c[6] for c in tri_cuts]
        + [c[3] for c in bnd_rlt_cuts]
        + [c[6] for c in wb_tri_cuts]
        + [c[2] for c in k5_cuts]
        + [c[4] for c in wb_k5_cuts]
        + [c[4] for c in rlt_cuts]
        + [c[4] for c in wb_rlt_cuts]
        + [c[4] for c in delta_bnd_cuts]
        + [c[2] for c in k7_cuts]
        + [c[4] for c in wb_k7_cuts]
        + [c[2] for c in k9_cuts]
    )
    all_frs = mu_fr + lam_fr + nu_fr + w_frs + [alp_fr, bet_fr, g0_fr, g1_fr, g2_fr, s0_fr, s1_fr]
    dens = [fr.denominator for fr in all_frs]
    dens.append(alp_fr.denominator * Q_bess)
    dens.append(bet_fr.denominator)
    # Critical S divisibility fix: LCM * 24 guarantees 4 | S, 6 | S, and 12 | S for arbitrary rational weights!
    L_den = math.lcm(*dens) * 24
    S = L_den * (n ** 4)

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

    # 1. tri_cuts: cost w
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

    # 2. boundary_rlt_cuts: cost w/6 for (0, n), w/2 otherwise
    for a_c, b_c, sg_c, w_fr in bnd_rlt_cuts:
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal bnd_rlt_cut w/2 divisibility failed")
        half_w = wi // 2
        delta_ab = sg_c * half_w
        M_int[a_c + 2][b_c + 2] -= delta_ab
        M_int[b_c + 2][a_c + 2] -= delta_ab

    # 3. wb_tri_cuts: cost w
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

    # 4. k5_cuts: cost 2*w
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

    # 5. wb_k5_cuts: cost 2*w
    wb_k5_cost = Fraction(0)
    for sb, vs, bw, bs, w_fr in wb_k5_cuts:
        wb_k5_cost += 2 * w_fr
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal wb_k5_cut w/2 divisibility failed")
        half_w = wi // 2
        for p_idx in range(4):
            vp = vs[p_idx]
            sg = bw * bs[p_idx]
            M_int[2][vp + 2] -= sg * half_w
            M_int[vp + 2][2] -= sg * half_w
            M_int[n + 2][vp + 2] -= (sg * sb) * half_w
            M_int[vp + 2][n + 2] -= (sg * sb) * half_w
        for p_idx in range(4):
            vp = vs[p_idx]
            bp = bs[p_idx]
            for q_idx in range(p_idx + 1, 4):
                vq = vs[q_idx]
                delta_ab = (bp * bs[q_idx]) * half_w
                M_int[vp + 2][vq + 2] -= delta_ab
                M_int[vq + 2][vp + 2] -= delta_ab

    # 6. rlt_cuts (optional under wrapped_v2): cost w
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

    # 7. wb_rlt_cuts (optional under wrapped_v2): cost w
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

    # 8. delta_bnd_cuts (Spin A, wrapped_v3): cost w/2 (typ 1,2) or w/6 (typ 3)
    for typ, i, sa, sb, w_fr in delta_bnd_cuts:
        wi = to_int(w_fr)
        require(wi % 4 == 0, "Internal delta_bnd_cut w/4 divisibility failed")
        half_w = wi // 2
        qtr_w = wi // 4
        if typ == 1:
            # 1/2 + sa*u_0 + (1/2)*sb*u_i - sb*delta*u_i + sa*sb*u_0*u_i >= 0
            M_int[0][2] -= sa * half_w; M_int[2][0] -= sa * half_w
            M_int[0][i + 2] -= sb * qtr_w; M_int[i + 2][0] -= sb * qtr_w
            M_int[1][i + 2] += sb * half_w; M_int[i + 2][1] += sb * half_w
            M_int[2][i + 2] -= (sa * sb) * half_w; M_int[i + 2][2] -= (sa * sb) * half_w
        elif typ == 2:
            # 1/2 + sa*u_n + (1/2)*sb*u_i + sb*delta*u_i + sa*sb*u_n*u_i >= 0
            M_int[0][n + 2] -= sa * half_w; M_int[n + 2][0] -= sa * half_w
            M_int[0][i + 2] -= sb * qtr_w; M_int[i + 2][0] -= sb * qtr_w
            M_int[1][i + 2] -= sb * half_w; M_int[i + 2][1] -= sb * half_w
            M_int[n + 2][i + 2] -= (sa * sb) * half_w; M_int[i + 2][n + 2] -= (sa * sb) * half_w
        elif typ == 3:
            # 1/6 + (1/2)*sa*u_0 + (1/2)*sb*u_n + sa*delta*u_0 - sb*delta*u_n + sa*sb*u_0*u_n >= 0
            M_int[0][2] -= sa * qtr_w; M_int[2][0] -= sa * qtr_w
            M_int[0][n + 2] -= sb * qtr_w; M_int[n + 2][0] -= sb * qtr_w
            M_int[1][2] -= sa * half_w; M_int[2][1] -= sa * half_w
            M_int[1][n + 2] += sb * half_w; M_int[n + 2][1] += sb * half_w
            M_int[2][n + 2] -= (sa * sb) * half_w; M_int[n + 2][2] -= (sa * sb) * half_w

    # 9. k7_cuts (7-point Heptagonal, wrapped_v3): cost 3*w
    k7_cost = Fraction(0)
    for vs, bs, w_fr in k7_cuts:
        k7_cost += 3 * w_fr
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal k7_cut w/2 divisibility failed")
        half_w = wi // 2
        for p_idx in range(7):
            vp = vs[p_idx]
            bp = bs[p_idx]
            for q_idx in range(p_idx + 1, 7):
                vq = vs[q_idx]
                delta_ab = (bp * bs[q_idx]) * half_w
                M_int[vp + 2][vq + 2] -= delta_ab
                M_int[vq + 2][vp + 2] -= delta_ab

    # 10. wb_k7_cuts (wrapped-boundary K7, wrapped_v3): cost 3*w
    wb_k7_cost = Fraction(0)
    for sb, vs, bw, bs, w_fr in wb_k7_cuts:
        wb_k7_cost += 3 * w_fr
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal wb_k7_cut w/2 divisibility failed")
        half_w = wi // 2
        for p_idx in range(6):
            vp = vs[p_idx]
            sg = bw * bs[p_idx]
            M_int[2][vp + 2] -= sg * half_w
            M_int[vp + 2][2] -= sg * half_w
            M_int[n + 2][vp + 2] -= (sg * sb) * half_w
            M_int[vp + 2][n + 2] -= (sg * sb) * half_w
        for p_idx in range(6):
            vp = vs[p_idx]
            bp = bs[p_idx]
            for q_idx in range(p_idx + 1, 6):
                vq = vs[q_idx]
                delta_ab = (bp * bs[q_idx]) * half_w
                M_int[vp + 2][vq + 2] -= delta_ab
                M_int[vq + 2][vp + 2] -= delta_ab

    # 11. k9_cuts (9-point Nonagonal, wrapped_v3): cost 4*w
    k9_cost = Fraction(0)
    for vs, bs, w_fr in k9_cuts:
        k9_cost += 4 * w_fr
        wi = to_int(w_fr)
        require(wi % 2 == 0, "Internal k9_cut w/2 divisibility failed")
        half_w = wi // 2
        for p_idx in range(9):
            vp = vs[p_idx]
            bp = bs[p_idx]
            for q_idx in range(p_idx + 1, 9):
                vq = vs[q_idx]
                delta_ab = (bp * bs[q_idx]) * half_w
                M_int[vp + 2][vq + 2] -= delta_ab
                M_int[vq + 2][vp + 2] -= delta_ab

    pd_method, rel_fl7 = exact_int_prove_pd(
        M_int,
        S,
        f"leaf[{leaf_idx}] (n={n}, tri={len(tri_cuts)}, bnd={len(bnd_rlt_cuts)}, "
        f"wbt={len(wb_tri_cuts)}, k5={len(k5_cuts)}, wbk5={len(wb_k5_cuts)}, "
        f"db={len(delta_bnd_cuts)}, k7={len(k7_cuts)}, wbk7={len(wb_k7_cuts)}, k9={len(k9_cuts)})",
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
    base_fr = (
        tr_WC
        - g0_fr
        - g2_fr / 12
        - lam_cost
        - alp_fr * var_hi
        - tri_cost
        - bnd_rlt_cost
        - wb_tri_cost
        - k5_cost
        - wb_k5_cost
        - rlt_cost
        - wb_rlt_cost
        - delta_bnd_cost
        - k7_cost
        - wb_k7_cost
        - k9_cost
    )

    lb_lo_fr = (base_fr - alp_fr * h_lo_fr * h_lo_fr + bet_fr * h_lo_fr) / (4 * N_pos)
    lb_hi_fr = (base_fr - alp_fr * h_hi_fr * h_hi_fr + bet_fr * h_hi_fr) / (4 * N_pos)
    cert_fr = lb_lo_fr if lb_lo_fr <= lb_hi_fr else lb_hi_fr
    cert_lb = frac_strict_lower_float(cert_fr)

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
            f"(floor_lo={frac_floor_decimal_str(lb_lo_fr, 16)}, floor_hi={frac_floor_decimal_str(lb_hi_fr, 16)})",
        )

    return {
        "idx": leaf_idx,
        "n": n,
        "formulation": p["form"],
        "num_tri_cuts": len(tri_cuts),
        "num_boundary_rlt_cuts": len(bnd_rlt_cuts),
        "num_wb_tri_cuts": len(wb_tri_cuts),
        "num_k5_cuts": len(k5_cuts),
        "num_wb_k5_cuts": len(wb_k5_cuts),
        "num_rlt_cuts": len(rlt_cuts),
        "num_wb_rlt_cuts": len(wb_rlt_cuts),
        "num_delta_bnd_cuts": len(delta_bnd_cuts),
        "num_k7_cuts": len(k7_cuts),
        "num_wb_k7_cuts": len(wb_k7_cuts),
        "num_k9_cuts": len(k9_cuts),
        "h_lo": p["h_lo_str"],
        "h_hi": p["h_hi_str"],
        "h_lo_fr": h_lo_fr,
        "h_hi_fr": h_hi_fr,
        "cert_lb": cert_lb,
        "cert_lb_floor12": frac_floor_decimal_str(cert_fr, 12),
        "cert_lb_floor16": frac_floor_decimal_str(cert_fr, 16),
        "cert_exact_fr": cert_fr,
        "pd_method": pd_method,
        "rel_margin_floor7": rel_fl7,
    }


def _expect_fail(label: str, mutated_leaf: dict, check_claimed_lb: bool = False) -> None:
    try:
        verify_leaf_pure_h(mutated_leaf, leaf_idx=0, check_claimed_lb=check_claimed_lb)
    except VerificationError:
        return
    raise RuntimeError(f"Negative control {label} failed to reject!")


def run_negative_controls_leaf(leaf: dict) -> int:
    """Run NC1-NC12 adversarial negative controls on a pure-h leaf."""
    n = require_strict_int(leaf.get("n"), "negative_control.leaf.n")

    # NC1: Inflated bound above exact rational floor
    c1 = copy.deepcopy(leaf)
    ck = "cert_lb_arb_lower" if "cert_lb_arb_lower" in c1 else "cert_lb_float64"
    c1[ck] = float(leaf[ck]) + 1e-7
    _expect_fail("NC1 (inflated bound)", c1, check_claimed_lb=True)

    # NC2: Tampered non-PD matrix (negative lambda)
    c2 = copy.deepcopy(leaf)
    c2["lam"][0] = -1.0
    _expect_fail("NC2 (non-PD tampering)", c2)

    # NC3: Invalid tri_cuts sign product -1
    c3 = copy.deepcopy(leaf)
    c3["tri_cuts"] = [[1, 2, 3, 1, 1, -1, 1e-3]]
    _expect_fail("NC3 (invalid tri sign product -1)", c3)

    # NC4: Illegal boundary cell index i=0 in tri_cuts
    c4 = copy.deepcopy(leaf)
    c4["tri_cuts"] = [[0, 2, 3, 1, 1, 1, 1e-3]]
    _expect_fail("NC4 (illegal tri boundary index i=0)", c4)

    # NC5: Negative tri_cuts weight
    c5 = copy.deepcopy(leaf)
    c5["tri_cuts"] = [[1, 2, 3, 1, 1, 1, -1e-4]]
    _expect_fail("NC5 (negative tri weight)", c5)

    # NC6: Non-zero alpha_c1 rejected in pure-h
    c6 = copy.deepcopy(leaf)
    c6["alpha_c1"] = 1e-4
    _expect_fail("NC6 (non-zero alpha_c1 in pure-h)", c6)

    # NC7: Bool-type tampering in cut index
    c7 = copy.deepcopy(leaf)
    c7["tri_cuts"] = [[True, 2, 3, 1, 1, 1, 1e-3]]
    _expect_fail("NC7 (bool-type cut index)", c7)

    # For NC8-NC11, test on wrapped_v2 formulation so the specific cut parsers reject them!
    def make_v2_copy():
        lv = copy.deepcopy(leaf)
        lv["formulation"] = "exact_u_random_offset_1d_bessel_wrapped_v2"
        return lv

    # NC8: Invalid boundary_rlt_cuts (interior pair & negative weight & invalid order)
    c8a = make_v2_copy(); c8a["boundary_rlt_cuts"] = [[1, 2, 1, 1e-3]]
    _expect_fail("NC8a (boundary_rlt interior pair)", c8a)
    c8b = make_v2_copy(); c8b["boundary_rlt_cuts"] = [[0, n, 1, -1e-4]]
    _expect_fail("NC8b (boundary_rlt negative weight)", c8b)
    c8c = make_v2_copy(); c8c["boundary_rlt_cuts"] = [[n, 0, 1, 1e-3]]
    _expect_fail("NC8c (boundary_rlt reversed pair)", c8c)

    # NC9: Invalid wb_tri_cuts (sign product -1, boundary idx 0, negative weight)
    c9a = make_v2_copy(); c9a["wb_tri_cuts"] = [[1, 1, 2, 1, 1, -1, 1e-3]]
    _expect_fail("NC9a (wb_tri sign product -1)", c9a)
    c9b = make_v2_copy(); c9b["wb_tri_cuts"] = [[1, 0, 2, 1, 1, 1, 1e-3]]
    _expect_fail("NC9b (wb_tri boundary idx 0)", c9b)
    c9c = make_v2_copy(); c9c["wb_tri_cuts"] = [[1, 1, 2, 1, 1, 1, -1e-4]]
    _expect_fail("NC9c (wb_tri negative weight)", c9c)

    # NC10: Invalid k5_cuts (duplicate/unsorted vertex, boundary vertex 0, invalid sign, negative weight)
    c10a = make_v2_copy(); c10a["k5_cuts"] = [[1, 1, 2, 3, 4, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC10a (k5 duplicate vertex)", c10a)
    c10b = make_v2_copy(); c10b["k5_cuts"] = [[0, 1, 2, 3, 4, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC10b (k5 boundary idx 0)", c10b)
    c10c = make_v2_copy(); c10c["k5_cuts"] = [[1, 2, 3, 4, 5, 1, 1, 1, 1, 2, 1e-3]]
    _expect_fail("NC10c (k5 invalid sign 2)", c10c)
    c10d = make_v2_copy(); c10d["k5_cuts"] = [[1, 2, 3, 4, 5, 1, 1, 1, 1, 1, -1e-4]]
    _expect_fail("NC10d (k5 negative weight)", c10d)

    # NC11: Invalid wb_k5_cuts (invalid sb, duplicate vertex, boundary idx n, invalid bw, negative weight)
    c11a = make_v2_copy(); c11a["wb_k5_cuts"] = [[0, 1, 2, 3, 4, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC11a (wb_k5 invalid sb=0)", c11a)
    c11b = make_v2_copy(); c11b["wb_k5_cuts"] = [[1, 1, 2, 2, 4, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC11b (wb_k5 duplicate vertex)", c11b)
    c11c = make_v2_copy(); c11c["wb_k5_cuts"] = [[1, 1, 2, 3, n, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC11c (wb_k5 boundary idx n)", c11c)
    c11d = make_v2_copy(); c11d["wb_k5_cuts"] = [[1, 1, 2, 3, 4, 0, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC11d (wb_k5 invalid bw=0)", c11d)
    c11e = make_v2_copy(); c11e["wb_k5_cuts"] = [[1, 1, 2, 3, 4, 1, 1, 1, 1, 1, -1e-4]]
    _expect_fail("NC11e (wb_k5 negative weight)", c11e)

    # NC12: Fail-closed — unknown cut/metadata key OR new cut type under legacy formulation
    c12a = make_v2_copy(); c12a["magic_cuts"] = [[1, 2, 1e-3]]
    _expect_fail("NC12a (unknown cut key magic_cuts under wrapped_v2)", c12a)
    c12a_fake = make_v2_copy(); c12a_fake["wb_k5_cuts_fake"] = [[1, 1, 2, 3, 4, 1, 1, 1, 1, 1, 1e-4]]
    _expect_fail("NC12a_fake (unknown cut-like key wb_k5_cuts_fake)", c12a_fake)
    c12a_v2 = make_v2_copy(); c12a_v2["tri_cuts_v2"] = [[1, 2, 3, 1, 1, 1, 1e-4]]
    _expect_fail("NC12a_v2 (unknown cut-like key tri_cuts_v2)", c12a_v2)
    c12a_mag = make_v2_copy(); c12a_mag["magic_cut_test"] = [[1, 2, 1e-4]]
    _expect_fail("NC12a_mag (unknown cut-like key magic_cut_test)", c12a_mag)
    c12a_ext = make_v2_copy(); c12a_ext["cuts_extra"] = [[1, 2, 1e-4]]
    _expect_fail("NC12a_ext (unknown cut-like key cuts_extra)", c12a_ext)
    c12a_meta = make_v2_copy(); c12a_meta["unrecognized_meta_field"] = 123
    _expect_fail("NC12a_meta (unknown non-cut metadata key)", c12a_meta)
    c12b = copy.deepcopy(leaf)
    c12b["formulation"] = "exact_u_random_offset_1d_bessel_metric_triangle"
    c12b["wb_tri_cuts"] = [[1, 1, 2, 1, 1, 1, 1e-3]]
    _expect_fail("NC12b (wb_tri_cuts under legacy metric_triangle)", c12b)
    c12c = copy.deepcopy(leaf)
    c12c["formulation"] = "exact_u_n3"
    c12c["tri_cuts"] = [[1, 2, 3, 1, 1, 1, 1e-3]]
    _expect_fail("NC12c (tri_cuts under legacy exact_u_n3)", c12c)

    def make_v3_copy():
        lv = copy.deepcopy(leaf)
        lv["formulation"] = "exact_u_random_offset_1d_bessel_wrapped_v3"
        return lv

    # NC13: Invalid delta_bnd_cuts (bad typ, boundary idx, bad typ=3 i!=0, negative weight, disallowed under v2)
    c13a = make_v3_copy(); c13a["delta_bnd_cuts"] = [[4, 1, 1, 1, 1e-3]]
    _expect_fail("NC13a (delta_bnd invalid typ=4)", c13a)
    c13b = make_v3_copy(); c13b["delta_bnd_cuts"] = [[1, 0, 1, 1, 1e-3]]
    _expect_fail("NC13b (delta_bnd typ=1 boundary i=0)", c13b)
    c13c = make_v3_copy(); c13c["delta_bnd_cuts"] = [[3, 1, 1, -1, 1e-3]]
    _expect_fail("NC13c (delta_bnd typ=3 nonzero i=1)", c13c)
    c13d = make_v3_copy(); c13d["delta_bnd_cuts"] = [[1, 1, 1, 1, -1e-4]]
    _expect_fail("NC13d (delta_bnd negative weight)", c13d)
    c13e = make_v2_copy(); c13e["delta_bnd_cuts"] = [[1, 1, 1, 1, 1e-4]]
    _expect_fail("NC13e (delta_bnd disallowed under wrapped_v2)", c13e)

    # NC14: Invalid k7_cuts (duplicate vertex, boundary vertex, bad sign, negative weight, disallowed under v2)
    c14a = make_v3_copy(); c14a["k7_cuts"] = [[1, 2, 2, 4, 5, 6, 7, 1, 1, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC14a (k7 duplicate vertex)", c14a)
    c14b = make_v3_copy(); c14b["k7_cuts"] = [[0, 2, 3, 4, 5, 6, 7, 1, 1, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC14b (k7 boundary idx 0)", c14b)
    c14c = make_v3_copy(); c14c["k7_cuts"] = [[1, 2, 3, 4, 5, 6, 7, 1, 1, 1, 1, 1, 1, 0, 1e-3]]
    _expect_fail("NC14c (k7 invalid sign 0)", c14c)
    c14d = make_v3_copy(); c14d["k7_cuts"] = [[1, 2, 3, 4, 5, 6, 7, 1, 1, 1, 1, 1, 1, 1, -1e-4]]
    _expect_fail("NC14d (k7 negative weight)", c14d)
    c14e = make_v2_copy(); c14e["k7_cuts"] = [[1, 2, 3, 4, 5, 6, 7, 1, 1, 1, 1, 1, 1, 1, 1e-4]]
    _expect_fail("NC14e (k7 disallowed under wrapped_v2)", c14e)

    # NC15: Invalid wb_k7_cuts
    c15a = make_v3_copy(); c15a["wb_k7_cuts"] = [[0, 1, 2, 3, 4, 5, 6, 1, 1, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC15a (wb_k7 invalid sb=0)", c15a)
    c15b = make_v3_copy(); c15b["wb_k7_cuts"] = [[1, 1, 2, 2, 4, 5, 6, 1, 1, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC15b (wb_k7 duplicate vertex)", c15b)
    c15c = make_v3_copy(); c15c["wb_k7_cuts"] = [[1, 1, 2, 3, 4, 5, n, 1, 1, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC15c (wb_k7 boundary idx n)", c15c)
    c15d = make_v2_copy(); c15d["wb_k7_cuts"] = [[1, 1, 2, 3, 4, 5, 6, 1, 1, 1, 1, 1, 1, 1, 1e-4]]
    _expect_fail("NC15d (wb_k7 disallowed under wrapped_v2)", c15d)

    # NC16: Invalid k9_cuts
    c16a = make_v3_copy(); c16a["k9_cuts"] = [[1, 2, 3, 3, 5, 6, 7, 8, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC16a (k9 duplicate vertex)", c16a)
    c16b = make_v3_copy(); c16b["k9_cuts"] = [[0, 2, 3, 4, 5, 6, 7, 8, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1e-3]]
    _expect_fail("NC16b (k9 boundary idx 0)", c16b)
    c16c = make_v3_copy(); c16c["k9_cuts"] = [[1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1e-4]]
    _expect_fail("NC16c (k9 negative weight)", c16c)
    c16d = make_v2_copy(); c16d["k9_cuts"] = [[1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1e-4]]
    _expect_fail("NC16d (k9 disallowed under wrapped_v2)", c16d)

    print("Negative controls: ALL 16 GROUPS (NC1-NC16) PASSED (fail-closed exact rational verification).")
    return 16


def verify_global_pure_h(data: dict, check_claimed_lb: bool = True) -> dict:
    """Verify a multi-leaf pure-h global certificate covering [0, 1] with zero gaps/overlaps."""
    require(isinstance(data, dict) and isinstance(data.get("leaves"), list) and len(data["leaves"]) > 0, "Missing non-empty leaves list")
    pi_bounds = compute_certified_pi_bounds()
    cur_h = Fraction(0)
    min_fr = None
    min_idx = -1
    leaf_results = []
    for idx, leaf in enumerate(data["leaves"]):
        res = verify_leaf_pure_h(leaf, leaf_idx=idx, check_claimed_lb=check_claimed_lb, pi_bounds=pi_bounds)
        require(
            res["h_lo_fr"] == cur_h,
            f"Partition gap/overlap at leaf {idx}: expected h_lo={cur_h}, got {res['h_lo_fr']}",
        )
        cur_h = res["h_hi_fr"]
        if min_fr is None or res["cert_exact_fr"] < min_fr:
            min_fr = res["cert_exact_fr"]
            min_idx = idx
        leaf_results.append(res)
    require(cur_h == Fraction(1), f"Partition must end at 1, got {cur_h}")
    require(min_fr is not None, "No leaves verified")
    if check_claimed_lb and "global_lb_arb_lower" in data:
        claimed_g = require_finite_float(data["global_lb_arb_lower"], "global_lb_arb_lower")
        require(min_fr >= Fraction(claimed_g), f"Claimed global_lb_arb_lower {claimed_g} exceeds exact floor {min_fr}")
    return {
        "num_leaves": len(leaf_results),
        "bottleneck_idx": min_idx,
        "global_lb": frac_strict_lower_float(min_fr),
        "global_lb_floor12": frac_floor_decimal_str(min_fr, 12),
        "global_lb_floor16": frac_floor_decimal_str(min_fr, 16),
        "global_lb_floor35": frac_floor_decimal_str(min_fr, 35),
        "leaf_results": leaf_results,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("path", help="Path to a pure-h leaf or global multi-leaf JSON")
    ap.add_argument("--negative-controls", action="store_true")
    ap.add_argument("--no-claim-check", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    p = Path(args.path)
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    if isinstance(data, dict) and "leaves" in data:
        gres = verify_global_pure_h(data, check_claimed_lb=not args.no_claim_check)
        b_res = gres["leaf_results"][gres["bottleneck_idx"]]
        min_rel = min(r["rel_margin_floor7"] for r in gres["leaf_results"])
        print(f"Mode              : GLOBAL MULTI-LEAF PURE-H CERTIFICATE ({gres['num_leaves']} leaves covering [0, 1])")
        print(f"File              : {p.name} (SHA-256: {sha})")
        print(
            f"Bottleneck Leaf   : Leaf {gres['bottleneck_idx']} (n={b_res['n']}, [{b_res['h_lo']}, {b_res['h_hi']}], "
            f"tri={b_res['num_tri_cuts']}, bnd={b_res['num_boundary_rlt_cuts']}, wbt={b_res['num_wb_tri_cuts']}, "
            f"k5={b_res['num_k5_cuts']}, wbk5={b_res['num_wb_k5_cuts']}, db={b_res['num_delta_bnd_cuts']}, "
            f"k7={b_res['num_k7_cuts']}, wbk7={b_res['num_wb_k7_cuts']}, k9={b_res['num_k9_cuts']})"
        )
        print(f"PD proof method   : {b_res['pd_method']} (Leaf0 rel>={b_res['rel_margin_floor7']}, all-leaf min rel>={min_rel})")
        print(f"Strict 12-dec LB  : C_1b >= {gres['global_lb_floor12']}")
        print(f"Strict 16-dec LB  : C_1b >= {gres['global_lb_floor16']}")
        print(f"Strict 35-dec LB  : C_1b >= {gres['global_lb_floor35']}")
        print(f"Elapsed           : {time.time() - t0:.2f}s")
        if args.negative_controls:
            run_negative_controls_leaf(data["leaves"][gres["bottleneck_idx"]])
    else:
        res = verify_leaf_pure_h(data, leaf_idx=0, check_claimed_lb=not args.no_claim_check)
        print(f"Mode              : SINGLE LEAF PURE-H CERTIFICATE")
        print(f"File              : {p.name} (SHA-256: {sha[:16]}...)")
        print(
            f"Grid & Cuts       : n={res['n']}, tri={res['num_tri_cuts']}, bnd={res['num_boundary_rlt_cuts']}, "
            f"wb_tri={res['num_wb_tri_cuts']}, k5={res['num_k5_cuts']}, wb_k5={res['num_wb_k5_cuts']}, "
            f"db={res['num_delta_bnd_cuts']}, k7={res['num_k7_cuts']}, wbk7={res['num_wb_k7_cuts']}, k9={res['num_k9_cuts']}, [{res['h_lo']}, {res['h_hi']}]"
        )
        print(f"PD proof method   : {res['pd_method']} (rel_margin >= {res['rel_margin_floor7']})")
        print(f"Strict 12-dec LB  : c* >= {res['cert_lb_floor12']}")
        print(f"Strict 16-dec LB  : c* >= {res['cert_lb_floor16']}")
        print(f"Elapsed           : {time.time() - t0:.2f}s")
        if args.negative_controls:
            run_negative_controls_leaf(data)


if __name__ == "__main__":
    main()
