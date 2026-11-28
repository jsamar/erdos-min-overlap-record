#!/usr/bin/env python3
"""
Standalone Zero-Assert Offline Verifier for `gcy-p41-erdos36-v2` (Erdős Problem #36)
====================================================================================
Self-contained, zero-`assert` offline verification suite (safe under BOTH `python -I`
and `python -O -I`, zero writes into the bundle directory unless `--report <path>` is passed).

Supports TWO independent rigorous proof backends for the 17-leaf SDP & upper witnesses:
  - Default mode (256-bit `python-flint` Arb + `numpy`):
      Proves strict positive definiteness on EVERY leaf with ZERO diagonal shift via
      TWO independent methods on `B = R M R^T`: (a) Gershgorin Circle Theorem AND
      (b) Zero-shift 256-bit Arb Cholesky, with strictly downward-floored 7-decimal diagnostics.
  - Pure-stdlib exact-arithmetic mode (`--exact-stdlib`, ZERO third-party packages!):
      Requires ONLY the Python 3 standard library (no `python-flint`, no `numpy`).
      Self-certifies 50-digit rational bounds `pi_lo < pi < pi_hi` via Machin's alternating
      series, constructs each leaf's exact scaled integer matrix `M_int = S * M(bess_lo)`,
      and proves `M > 0` in 100% exact Python integer arithmetic via `E = Q^2 M_int - S B B^T`
      strict Gershgorin diagonal dominance (with exact `Fraction` LDL^T fallback), plus exact
      rational/integer verification of `Step1200` and `PWL600` cubic critical points.

Stages verified (with explicit per-stage wall-clock timing):
  0. AST zero-`assert` self-audit, exact directory/file disk manifest (0 stray files/dirs,
     0 `__pycache__`), and bit-exact SHA-256 verification of all 10 sealed payload files.
  1. Global 1D Bessel Random-Offset Exact-`u` SDP (`data/cert_global_1d_bessel_v2.json`):
     exact `Fraction` gap-free cover of `[0, 1]`, fail-closed field/finiteness/concavity checks,
     strict PD proof on all 17 leaves, concave endpoint & interior checks, strict downward floors.
  2. Self-Contained Upper Witnesses (`data/upper_pwl_dg1_n600.json`, `data/upper_step_n1200.json`):
     exact integer cubic cross-correlation + Fubini identity + root isolation (`PWL600`), exact
     carry-free Kronecker convolution (`Step1200`), active check of stored `ub_arb_hi >= computed`,
     strict upward ceilings, and self-contained `|h(f)| < 0.006` localization separation.
  3. Tightened Computed <-> `MANUSCRIPT.md` <-> `README.md` <-> Lean parity check (17-row ledger,
     outward-rounding token scan rejecting rounded-up lowers & rounded-down uppers, comment-stripped
     Lean declaration checks).
  4. 18 built-in planted negative controls (all must raise `VerificationError`).
  5. Pinned zero-Mathlib Lean 4.34.1 compilation (`-DwarningAsError=true`), `trustLevel = 0`
     kernel replay via `lean/CheckReplay.lean` with cryptographic canonical kernel `Expr` type
     pinning across all 11 targets (`0 Classical.choice`), and 4/4 planted Lean control refutations
     (pass `--skip-lean` to skip stage 5; explicit `--lean` / `LEAN_BIN` fails closed).

Author: Sonny
"""
from __future__ import annotations

import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import argparse
import ast
import copy
import hashlib
import json
import math
import operator
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
LEAN_DIR = ROOT / "lean"
EXPECTED_LEAN_VERSION = "4.34.1"
EXPECTED_LEAN_CONSTANTS = 180

EXPECTED_SEALED_FILES = {
    "LICENSE-CC-BY-4.0.txt",
    "MANUSCRIPT.md",
    "README.md",
    "data/cert_global_1d_bessel_v2.json",
    "data/upper_pwl_dg1_n600.json",
    "data/upper_step_n1200.json",
    "lean/CheckReplay.lean",
    "lean/Erdos36V2Certified.lean",
    "lean/Erdos36V2Certified_planted_fail.lean",
    "scripts/verify_bundle.py",
}
EXPECTED_BUNDLE_FILES = EXPECTED_SEALED_FILES | {"SHA256SUMS.txt"}
EXPECTED_BUNDLE_DIRS = ["data", "lean", "scripts"]

# Pinned Lean 4.34.1 targets: (decl_name, exact_axioms_set, expected_sha256(levelParams + " " + exprCanon cinfo.type))
LEAN_TARGETS_SPEC: list[tuple[str, set[str], str]] = [
    (
        "Erdos36V2Certified.theorem1_reflection_and_complement_moment_symmetries",
        {"propext", "Quot.sound"},
        "a7f79da88bf6a0b2f1894ee3f0ac33fef4e80caf0d6d81e1a31cd103a9d4189b",
    ),
    (
        "Erdos36V2Certified.theorem2_overlap_reflection_and_complement_invariance",
        {"propext", "Quot.sound"},
        "152f912cde0a518f8f6b03a639bd27a49d5e973c9a9c3383d0b1c1c610afc57e",
    ),
    (
        "Erdos36V2Certified.theorem3_linear_moment_exact_range",
        {"propext", "Quot.sound"},
        "e1284d053caee0dad71e1c4f54a7b9b79c2997317f788f4d0ff4fe9130f051e4",
    ),
    (
        "Erdos36V2Certified.theorem4_exact_u_bilinear_and_nullspace_identities",
        {"propext", "Quot.sound"},
        "56b3d6f50316c9263f96881c60b8cec709cada6ca3a3ddcd605260db74f53b77",
    ),
    (
        "Erdos36V2Certified.theorem5_concave_quadratic_two_endpoint_min",
        {"propext", "Quot.sound"},
        "e4bbb712f485cbe340d0f102f1c364deacc31750fa40d44ae2a891fa56d841c2",
    ),
    (
        "Erdos36V2Certified.theorem6_gap_free_tiling_cover_soundness",
        {"propext", "Quot.sound"},
        "da29b8c505f65c739207554a28dd748714cce82f148e01c8ad32aed0264156b3",
    ),
    (
        "Erdos36V2Certified.theorem6b_symmetric_cover_soundness",
        {"propext", "Quot.sound"},
        "a9dbc464b682162ec7d1690f39460a4e3e73545e6d55337adf684746ceb6934b",
    ),
    (
        "Erdos36V2Certified.theorem7_minimizer_localization_soundness",
        {"propext", "Quot.sound"},
        "831338dabb29f4619101583c1028834796e5841fb825ad2d07010de46b638bfe",
    ),
    (
        "Erdos36V2Certified.theorem8_piecewise_linear_max_principle",
        {"propext", "Quot.sound"},
        "e7fd95d988d42a8248205c64ebdf36c7850708a45a56414f12ab098748b98edb",
    ),
    (
        "Erdos36V2Certified.theorem9_frozen_cover_exact_tiling_cert",
        set(),
        "ec3f7804e9eb0810cbbb5754e83a2518047c39e710b0d7ed6aa470b9482ad8ac",
    ),
    (
        "Erdos36V2Certified.theorem10_frozen_outward_bracket_and_localization_cert",
        set(),
        "552a591f4e090e9dd7e325c7977d53f92d41d32dc12889252ba8e435b7303e66",
    ),
]
LEAN_TARGETS = [item[0] for item in LEAN_TARGETS_SPEC]

# B3+: Pinned canonical (kind, levelParams, type, value) SHA-256 digests for ALL 41 local non-theorem helper declarations
PINNED_LEAN_HELPER_DEFS: dict[str, str] = {
    "Erdos36V2Certified.discreteOverlap": "1ca914965488f4a1f2019a53a2b2f6bb27698ab779e1e3e497dbafa19f17213c",
    "Erdos36V2Certified.frozen17Leaves": "7b2eb32bb44b48a4f3fc1d1119a0e6ed097b8eef19fc204fb0c90a274a24ec38",
    "Erdos36V2Certified.frozenOuter14Leaves": "c10dc47eda878211a71d86526563fe077f952f1df21b20186783ed10ed22fc7d",
    "Erdos36V2Certified.globalLbFloor12": "4f998798356d31607884e5899630d755e16056af7746c129bb07370a7c8bbecb",
    "Erdos36V2Certified.isGapFreeCover": "d7c1d0b9851a24ca22a4a31cd1849f8768095d402d2ba35a55b5fb5ddc378aa6",
    "Erdos36V2Certified.isGapFreeCover._f": "f0119a632959c8b2c3ae3aef17a8c3296d268eea962c3767a83ac3ce2022ddb6",
    "Erdos36V2Certified.isGapFreeCover._sunfold": "82ad744865a72dfebcd8a0eb28b40732d9d94112f5843ee7130d29eab980bed4",
    "Erdos36V2Certified.isGapFreeCover.match_1": "38baac31f35a1aa26556711622e40d938cab63cb8c401ff425e766bce3d63247",
    "Erdos36V2Certified.listConstDot": "b0b94ec715afd882284ac30b41258cbc4e68e721bc30f1e99485aa59f1f2226d",
    "Erdos36V2Certified.listConstDot._f": "5bc6797f637ad0a3e5e29df5792d086fd0d98430ce8e5261e18f6d2f0f82ae10",
    "Erdos36V2Certified.listConstDot._sunfold": "7a096adf071ee993f119522d85f2c5fe9f3ce34d88f5fdced3077eb9662958b7",
    "Erdos36V2Certified.listDot": "e403052fb91ba5597610c5176ca206caa6dde11469074ec21062dc490c288fd4",
    "Erdos36V2Certified.listDot._f": "5c6810fae2c3f22f7252d9d46b4b09afd8450a0f638408d997de229641b55d52",
    "Erdos36V2Certified.listDot._sparseCasesOn_1": "7f06997a0f1de387f9cc9baa444fe1a224832e14996e6639d9acd19cea7531f3",
    "Erdos36V2Certified.listDot._sunfold": "970a72982e447b38ba4f60768dffcc6adc895408a4c8439a1ba89cb228284f75",
    "Erdos36V2Certified.listDot.match_1": "5806e4f9febb7a2a0fbfa6c1193631288082230ff1b5cb20987a756492994902",
    "Erdos36V2Certified.listSum": "a1c80cc03e089886c90ebf0902139689441a0ee8340391b25c980503e210b7b5",
    "Erdos36V2Certified.listSum._f": "3f6339a54eba6a0d2a534c6578a7ca09f742bf9642f2da190dbb16eeb05f129d",
    "Erdos36V2Certified.listSum._sunfold": "32e3e73dadbe2e9ec0a82401026eb0a5489df272d246d5509da79552e61386d1",
    "Erdos36V2Certified.listSum.match_1": "20d57303c46941b4ace697538109fd10f4f55a0764b37a8519b235878e593de0",
    "Erdos36V2Certified.outer0006LbFloor12": "eac81c3aa5cdfd05dfda9cc9fd6335d4ade47a68f6220e6597049b998c9a10b0",
    "Erdos36V2Certified.pwl600UbCeil12": "a7328bb73c1d3c1a4ef2303918b7914eae77558b8a1eab53b9581ced98d6ff3b",
    "Erdos36V2Certified.quadBound": "328d0dad8850c23af17ad1ea1d8b94bd5b1da1e06d93036c7f4b238bed689c32",
    "Erdos36V2Certified.scaledMoment": "ddf3d24d2ea9c215d197b34d6f24fa77132ee8456b490de067a71563a7a0dea1",
    "Erdos36V2Certified.step1200Den": "9e1da059d3b401d84ae722177ddbe220597195c06c0d1d89cdeb2ea29bf031d1",
    "Erdos36V2Certified.step1200Num": "b589a733e0674b99b47e879593fcb21876046c9e4709939e2d6034ddbb0d691e",
    "Erdos36V2Certified.step1200UbCeil12": "a37e75540538022c18a08de1c37a77f5e9cc915f6cae067767b6fc4cc89873fd",
    "Erdos36V2Certified.sumRange": "7543a53372c7eaffc1e89b8713407705a7b64670c2442202152ead1bb83b7bd9",
    "Erdos36V2Certified.sumRange._f": "d08e9728cc3bb5c58d7133f751ed9a194a00c5fd6726dfeba415640e7f3280b5",
    "Erdos36V2Certified.sumRange._sunfold": "0c2ece38f21a46e843817e9b07921a38318ca498e804b2f92262d02c15a19cb6",
    "Erdos36V2Certified.sumRange.match_1": "ff8b110aa322558359c057547400a61fbb0cb0b310c3bb9a2ed1f5d4fc5c47ea",
    "Erdos36V2Certified.theorem2_overlap_reflection_and_complement_invariance.match_1_1": "0ec64352638c627377e0be3fdb613703ea86aad958c761fa500d45b03c618812",
    "Erdos36V2Certified.theorem2_overlap_reflection_and_complement_invariance.match_1_13": "09fa7cb849c35d311be806f73b2d065c56889132313a5c81f88df545e9909a3c",
    "Erdos36V2Certified.theorem2_overlap_reflection_and_complement_invariance.match_1_16": "36f6a94144884582e6e02c2d208c677ed5766c5092365c22f88fc63d70a31402",
    "Erdos36V2Certified.theorem2_overlap_reflection_and_complement_invariance.match_1_26": "7079ea38c1abcbaa0a6607bf03fb6c194ae63ca7693392ace9ff03bdecd2a69d",
    "Erdos36V2Certified.theorem2_overlap_reflection_and_complement_invariance.match_1_3": "f9f3be87ec7836bf77955b3b496b5e26f891664efa0e82ebba786c516a19b7ed",
    "Erdos36V2Certified.theorem3_linear_moment_exact_range.match_1_4": "bc4d67d18eb693704b7eb5a95251065ab2ab6c9e0321db4730a39782eb727409",
    "_private.Erdos36V2Certified.0.Erdos36V2Certified.isGapFreeCover.match_1.splitter": "a02b47fd7be3f2379cfb308595225640eb2114df964be200ede0acce6b80aadb",
    "_private.Erdos36V2Certified.0.Erdos36V2Certified.listSum.match_1.splitter": "aa736340b954c955e1a432d51e766b597d1530f083875aaca0c2ab0d7cced101",
    "_private.Erdos36V2Certified.0.Erdos36V2Certified.sumRange.match_1.splitter": "1af5d34ffba1e7baff6e3f595a33edbf6e18bb722b5d54a2c319a51d06914d45",
    "_private.Erdos36V2Certified.0.Erdos36V2Certified.sumRange_sharp_abs_weight.match_1_1": "c5054c150b94cc7efaf6a88478b61149c78fa514170d85acf10b7ca77c25b449",
}
EXPECTED_LEAN_PLANTED_REFUTATIONS = 4
EXPECTED_LEAN_PLANTED_GOALS = [
    "isGapFreeCover 0 10000 (List.take 1 frozen17Leaves ++ List.drop 2 frozen17Leaves) = true",
    "step1200Num * 1000000000000 ≤ 380871622312 * step1200Den",
    "quadBound (-1) (-2) 10 0 ≤ quadBound (-1) (-2) 10 1",
    "outer0006LbFloor12 ≤ pwl600UbCeil12",
]

LEAN_ESCAPE_RX = re.compile(
    r"\bsorry\b|\badmit\b|native_decide|ofReduceBool|implemented_by|@\[extern|\baxiom\b|\bunsafe\b"
)

# Lazily loaded optional third-party modules (NEVER imported in --exact-stdlib mode)
_FLINT = None
_NP = None


def _get_arb_deps():
    global _FLINT, _NP
    if _FLINT is None or _NP is None:
        try:
            import flint as _flint_mod
            import numpy as _np_mod
        except ImportError as exc:
            raise VerificationError(
                f"Default Arb mode requires python-flint and numpy ({exc}); "
                "re-run with --exact-stdlib for zero-dependency pure-Python exact verification."
            ) from exc
        _FLINT = _flint_mod
        _NP = _np_mod
    return _FLINT, _NP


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


# =============================================================================
# EXACT RATIONAL & ARB OUTWARD-ROUNDING PRIMITIVES
# =============================================================================

def frac_floor_decimal_str(fr: Fraction, decimals: int = 12) -> str:
    """Return exact downward-truncated decimal string `k / 10^d <= fr` in exact Python int arithmetic."""
    scale = 10 ** decimals
    k = (fr.numerator * scale) // fr.denominator
    require(Fraction(k, scale) <= fr, "Internal Fraction floor invariant failed")
    sign = "-" if k < 0 else ""
    ak = abs(k)
    ip, fp = divmod(ak, scale)
    return f"{sign}{ip}.{fp:0{decimals}d}"


def frac_ceil_decimal_str(fr: Fraction, decimals: int = 12) -> str:
    """Return exact upward-rounded decimal string `k / 10^d >= fr` in exact Python int arithmetic."""
    scale = 10 ** decimals
    num = fr.numerator * scale
    den = fr.denominator
    k = -((-num) // den)
    require(Fraction(k, scale) >= fr, "Internal Fraction ceiling invariant failed")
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


def frac_strict_upper_float(fr: Fraction) -> float:
    """Return an IEEE-754 float rigorously verified `Fraction(f) >= fr` in exact arithmetic."""
    f = float(fr)
    require(math.isfinite(f), f"Non-finite float in frac_strict_upper_float: {f}")
    while Fraction(f) < fr:
        f = math.nextafter(f, math.inf)
        require(math.isfinite(f), "Overflow in frac_strict_upper_float")
    require(Fraction(f) >= fr, "Internal upper float invariant failed")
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


def arb_from_fraction(fr: Fraction):
    flint, _ = _get_arb_deps()
    return flint.arb(fr.numerator) / flint.arb(fr.denominator)


def arb_strict_lower_float(ball) -> float:
    """Return an IEEE-754 float rigorously verified `<= ball` in 256-bit Arb."""
    flint, _ = _get_arb_deps()
    require(ball.is_finite(), f"Non-finite Arb ball in arb_strict_lower_float: {ball}")
    f = float(ball.lower())
    require(math.isfinite(f), f"Non-finite float lower bound in arb_strict_lower_float: {f}")
    while not bool(ball >= flint.arb(f)):
        f = math.nextafter(f, -math.inf)
        require(math.isfinite(f), "Underflow to non-finite float in arb_strict_lower_float")
    return f


def arb_strict_upper_float(ball) -> float:
    """Return an IEEE-754 float rigorously verified `>= ball` in 256-bit Arb."""
    flint, _ = _get_arb_deps()
    require(ball.is_finite(), f"Non-finite Arb ball in arb_strict_upper_float: {ball}")
    f = float(ball.upper())
    require(math.isfinite(f), f"Non-finite float upper bound in arb_strict_upper_float: {f}")
    while not bool(ball <= flint.arb(f)):
        f = math.nextafter(f, math.inf)
        require(math.isfinite(f), "Overflow to non-finite float in arb_strict_upper_float")
    return f


def arb_floor_decimal_str(ball, decimals: int = 12) -> str:
    """Return exact downward-truncated decimal string `k / 10^d <= ball` certified in 256-bit Arb."""
    flint, _ = _get_arb_deps()
    require(ball.is_finite(), f"Non-finite Arb ball in arb_floor_decimal_str: {ball}")
    scale = 10 ** decimals
    lo_f = float(ball.lower())
    require(math.isfinite(lo_f), f"Non-finite lower endpoint in arb_floor_decimal_str: {lo_f}")
    k = math.floor(lo_f * scale) + 2
    while not bool(ball >= flint.arb(k) / flint.arb(scale)):
        k -= 1
    while bool(ball >= flint.arb(k + 1) / flint.arb(scale)):
        k += 1
    require(bool(ball >= flint.arb(k) / flint.arb(scale)), "Internal floor invariant failed")
    sign = "-" if k < 0 else ""
    ak = abs(k)
    ip, fp = divmod(ak, scale)
    return f"{sign}{ip}.{fp:0{decimals}d}"


def arb_ceil_decimal_str(ball, decimals: int = 12) -> str:
    """Return exact upward-rounded decimal string `k / 10^d >= ball` certified in 256-bit Arb."""
    flint, _ = _get_arb_deps()
    require(ball.is_finite(), f"Non-finite Arb ball in arb_ceil_decimal_str: {ball}")
    scale = 10 ** decimals
    hi_f = float(ball.upper())
    require(math.isfinite(hi_f), f"Non-finite upper endpoint in arb_ceil_decimal_str: {hi_f}")
    k = math.ceil(hi_f * scale) - 2
    while not bool(ball <= flint.arb(k) / flint.arb(scale)):
        k += 1
    while bool(ball <= flint.arb(k - 1) / flint.arb(scale)):
        k -= 1
    require(bool(ball <= flint.arb(k) / flint.arb(scale)), "Internal ceiling invariant failed")
    sign = "-" if k < 0 else ""
    ak = abs(k)
    ip, fp = divmod(ak, scale)
    return f"{sign}{ip}.{fp:0{decimals}d}"


# =============================================================================
# STAGE 0: AST ZERO-ASSERT & MANIFEST + SHA-256 INTEGRITY
# =============================================================================

def check_zero_asserts() -> int:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(n_assert == 0, f"Forbidden assert statements found in verify_bundle.py: {n_assert}")
    return n_assert


def check_manifest_and_sha256(root: Path) -> int:
    disk_dirs = sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_dir())
    require(
        disk_dirs == EXPECTED_BUNDLE_DIRS,
        f"Unexpected directory tree in bundle root: found {disk_dirs}, expected {EXPECTED_BUNDLE_DIRS}",
    )
    disk_files = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
    unexpected = sorted(disk_files - EXPECTED_BUNDLE_FILES)
    missing = sorted(EXPECTED_BUNDLE_FILES - disk_files)
    require(not unexpected, f"Unexpected extra files on disk in bundle root: {unexpected}")
    require(not missing, f"Missing required bundle files on disk: {missing}")

    sums_path = root / "SHA256SUMS.txt"
    require(sums_path.is_file(), f"Missing SHA256SUMS.txt: {sums_path}")
    seen: set[str] = set()
    for raw_line in sums_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        require("  " in line, f"Malformed SHA256SUMS.txt line: {raw_line!r}")
        expected, rel = line.split("  ", 1)
        require(
            len(expected) == 64 and all(ch in "0123456789abcdefABCDEF" for ch in expected),
            f"Malformed SHA-256 hex digest on {rel}: {expected!r}",
        )
        require(rel not in seen, f"Duplicate entry in SHA256SUMS.txt: {rel}")
        require(rel in EXPECTED_SEALED_FILES, f"Unexpected entry in SHA256SUMS.txt: {rel}")
        target = root / rel
        require(target.is_file(), f"Missing sealed file listed in SHA256SUMS.txt: {rel}")
        actual = hashlib.sha256(target.read_bytes()).hexdigest().lower()
        require(actual == expected.lower(), f"SHA256 mismatch on {rel}: got {actual}, expected {expected.lower()}")
        seen.add(rel)
    require(seen == EXPECTED_SEALED_FILES, f"SHA256SUMS.txt coverage mismatch: {sorted(seen)}")
    return len(seen)


# =============================================================================
# STAGE 1A: GLOBAL 1D BESSEL EXACT-u SDP (256-BIT ARB DUAL PSD BACKEND)
# =============================================================================

def _parse_and_validate_leaf_fields(leaf: dict, leaf_idx: int) -> dict:
    require(isinstance(leaf, dict), f"Leaf {leaf_idx} is not a JSON object")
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

    form = leaf.get("formulation")
    require(form == "exact_u_n3", f"Leaf {leaf_idx}: unexpected formulation {form!r} (expected 'exact_u_n3')")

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
        "n": n, "m": m, "form": form,
        "h_lo_str": str(leaf["h_lo"]), "h_hi_str": str(leaf["h_hi"]),
        "h_lo_fr": h_lo_fr, "h_hi_fr": h_hi_fr,
        "mu": mu, "lam": lam, "nu": nu,
        "alpha": alpha, "beta": beta,
        "gamma0": gamma0, "gamma1": gamma1, "gamma2": gamma2,
        "s0": s0, "s1": s1,
    }


def arb_psd_dual_zero_shift(M_mat, dim: int, label: str) -> tuple[float, float, str, str]:
    """Prove M_mat >> 0 strictly in 256-bit Arb via TWO independent zero-shift methods on B = R M R^T:
      1. Gershgorin Circle Theorem (strict diagonal dominance, zero Cholesky code), AND
      2. Zero-shift 256-bit Arb Cholesky factorization (`s_i > 0` strictly at every pivot).
    Returns strictly downward-floored floats and 7-decimal strings (never rounded UP to 1.0000).
    """
    flint, np = _get_arb_deps()
    arb = flint.arb
    amat = flint.arb_mat

    for i in range(dim):
        for k in range(i, dim):
            require(M_mat[i, k].is_finite(), f"{label}: non-finite entry M[{i},{k}]")
            if i != k:
                require(M_mat[k, i].is_finite(), f"{label}: non-finite entry M[{k},{i}]")
                require(M_mat[i, k].overlaps(M_mat[k, i]), f"{label}: asymmetric M[{i},{k}] vs M[{k},{i}]")
                sym_ik = (M_mat[i, k] + M_mat[k, i]) * (arb(1) / arb(2))
                M_mat[i, k] = sym_ik
                M_mat[k, i] = sym_ik

    M_f = np.empty((dim, dim), dtype=np.float64)
    for i in range(dim):
        for k in range(dim):
            M_f[i, k] = float(M_mat[i, k].mid())
    require(bool(np.all(np.isfinite(M_f))), f"{label}: non-finite float midpoint matrix M_f")
    M_f = 0.5 * (M_f + M_f.T)
    w, V = np.linalg.eigh(M_f)
    inv_sqrt_w = 1.0 / np.sqrt(np.maximum(w, 1e-12))
    R_f = inv_sqrt_w[:, None] * V.T
    require(bool(np.all(np.isfinite(R_f))), f"{label}: non-finite congruence preconditioner R_f")

    R_a = amat([[arb(float(R_f[i, k])) for k in range(dim)] for i in range(dim)])
    B_a = R_a * M_mat * R_a.transpose()

    # Method A: Strict Gershgorin Circle Theorem (diagonal dominance, zero Cholesky!)
    min_gersh = float("inf")
    min_gersh_ball = None
    for i in range(dim):
        require(B_a[i, i].is_finite(), f"{label}: non-finite diagonal B[{i},{i}]")
        off_sum = arb(0)
        for j in range(dim):
            if j != i:
                require(B_a[i, j].is_finite(), f"{label}: non-finite entry B[{i},{j}]")
                off_sum += abs(B_a[i, j])
        margin = B_a[i, i] - off_sum
        require(
            margin.is_finite() and bool(margin > arb(0)),
            f"256-bit Arb Gershgorin dominance failed on {label} at row i={i} (margin={margin})",
        )
        m_lo = arb_strict_lower_float(margin)
        require(math.isfinite(m_lo) and m_lo > 0.0, f"Non-finite/non-positive Gershgorin margin on {label}")
        if min_gersh_ball is None or m_lo < min_gersh:
            min_gersh = m_lo
            min_gersh_ball = margin

    # Method B: Strict Zero-Shift 256-bit Arb Cholesky factorization on B_a
    L = [[arb(0) for _ in range(dim)] for _ in range(dim)]
    min_piv = float("inf")
    min_piv_ball = None
    for i in range(dim):
        for j in range(i):
            s = B_a[i, j]
            for p in range(j):
                s -= L[i][p] * L[j][p]
            L[i][j] = s / L[j][j]
        s = B_a[i, i]
        for p in range(i):
            s -= L[i][p] * L[i][p]
        require(
            s.is_finite() and bool(s > arb(0)),
            f"256-bit Arb Cholesky failed on {label} at pivot i={i} (s={s})",
        )
        piv_lo = arb_strict_lower_float(s)
        require(math.isfinite(piv_lo) and piv_lo > 0.0, f"Non-finite/non-positive Cholesky pivot on {label}")
        if min_piv_ball is None or piv_lo < min_piv:
            min_piv = piv_lo
            min_piv_ball = s
        L[i][i] = s.sqrt()

    gersh_fl7 = arb_floor_decimal_str(min_gersh_ball, 7)
    piv_fl7 = arb_floor_decimal_str(min_piv_ball, 7)
    # Strict downward diagnostic invariant: displayed number MUST be <= exact 256-bit Arb lower bound
    require(
        bool(min_gersh_ball >= arb_from_fraction(Fraction(gersh_fl7))) and float(gersh_fl7) <= min_gersh,
        f"{label}: Gershgorin diagnostic floor invariant violated ({gersh_fl7} vs {min_gersh})",
    )
    require(
        bool(min_piv_ball >= arb_from_fraction(Fraction(piv_fl7))) and float(piv_fl7) <= min_piv,
        f"{label}: Cholesky pivot diagnostic floor invariant violated ({piv_fl7} vs {min_piv})",
    )
    return min_gersh, min_piv, gersh_fl7, piv_fl7


def verify_leaf_arb(
    leaf: dict,
    leaf_idx: int = 0,
    check_claimed_lb: bool = True,
    bessel_const_override: int | None = None,
) -> dict:
    """Verify one 1D Bessel Random-Offset exact_u_n3 leaf in 256-bit Arb with ZERO diagonal shift."""
    flint, _ = _get_arb_deps()
    flint.ctx.prec = 256
    arb = flint.arb
    amat = flint.arb_mat

    p = _parse_and_validate_leaf_fields(leaf, leaf_idx)
    n, m = p["n"], p["m"]
    mu, lam, nu = p["mu"], p["lam"], p["nu"]
    alpha, beta = p["alpha"], p["beta"]
    gamma0, gamma1, gamma2 = p["gamma0"], p["gamma1"], p["gamma2"]
    s0, s1 = p["s0"], p["s1"]
    h_lo_fr, h_hi_fr = p["h_lo_fr"], p["h_hi_fr"]

    mu_a = [arb(x) for x in mu]
    N_pos = arb(0)
    for idx in range(2 * n + 1):
        j = idx - n
        Ij = arb(1) / arb(2) if abs(j) == n else arb(1)
        if bool(mu_a[idx] > arb(0)):
            N_pos += mu_a[idx] * Ij
    require(N_pos.is_finite() and bool(N_pos > arb(0)), f"Leaf {leaf_idx}: N_pos must be finite and strictly positive")

    Delta_a = arb(2) / arb(n)
    wh_a = [-Delta_a * ((arb(i) + arb(1) / arb(2)) * Delta_a - arb(1)) for i in range(m)]
    cbar_a = [arb(1) / arb(2)] + [arb(1)] * (n - 1) + [arb(1) / arb(2)]
    pi_a = arb.pi()
    bess_num = 4 if bessel_const_override is None else int(bessel_const_override)
    require(bess_num == 4, f"Leaf {leaf_idx}: invalid Bessel constant {bess_num} (exact value is 4)")
    bess_a = arb(bess_num) / (pi_a * pi_a * arb(n**3))
    var_a = arb(bess_num) / (pi_a * pi_a * arb(n * n))
    inv_n = arb(1) / arb(n)
    half = arb(1) / arb(2)
    alp_a = arb(alpha)
    bet_a = arb(beta)
    s0_a = arb(s0)
    s1_a = arb(s1)

    W_a = [[arb(0) for _ in range(m)] for _ in range(m)]
    K_a = [[arb(0) for _ in range(m)] for _ in range(m)]
    for i in range(m):
        for k in range(m):
            ai = mu_a[k - i + n] * (arb(2) * inv_n)
            at = mu_a[i - k + n] * (arb(2) * inv_n)
            W_a[i][k] = half * (ai + at)
            K_a[i][k] = half * (ai - at)

    r0_a = []
    veff_a = []
    for i in range(m):
        kc = arb(0)
        for k in range(m):
            kc += K_a[i][k] * cbar_a[k]
        r0_a.append(arb(2) * kc - bet_a * wh_a[i] + s0_a)
        veff_a.append(K_a[i][n] - K_a[i][0] + s1_a)

    D_mat = m + 2
    M_mat = amat(D_mat, D_mat)
    M_mat[0, 0] = arb(gamma0)
    M_mat[0, 1] = half * arb(gamma1)
    M_mat[1, 0] = half * arb(gamma1)
    M_mat[1, 1] = arb(gamma2)
    for i in range(m):
        M_mat[0, i + 2] = half * r0_a[i]
        M_mat[i + 2, 0] = half * r0_a[i]
        M_mat[1, i + 2] = veff_a[i]
        M_mat[i + 2, 1] = veff_a[i]
    for i in range(m):
        for k in range(m):
            val = half * (arb(nu[i]) + arb(nu[k])) + alp_a * wh_a[i] * wh_a[k] - W_a[i][k]
            if i == k:
                val += arb(lam[i]) + alp_a * bess_a
            elif (i == 0 and k == n) or (i == n and k == 0):
                val += alp_a * bess_a
            M_mat[i + 2, k + 2] = val

    min_gersh, min_piv, gersh_fl7, piv_fl7 = arb_psd_dual_zero_shift(M_mat, D_mat, f"leaf[{leaf_idx}] (n={n})")

    tr_WC = arb(0)
    for i in range(m):
        for k in range(m):
            if (i == 0 and k == 0) or (i == n and k == n):
                cij = arb(1) / arb(3)
            elif (i == 0 and k == n) or (i == n and k == 0):
                cij = arb(1) / arb(6)
            elif i == 0 or i == n or k == 0 or k == n:
                cij = arb(1) / arb(2)
            else:
                cij = arb(1)
            tr_WC += W_a[i][k] * cij

    c_sq_a = [arb(1) / arb(3)] + [arb(1)] * (n - 1) + [arb(1) / arb(3)]
    lam_cost = arb(0)
    for i in range(m):
        lam_cost += arb(lam[i]) * c_sq_a[i]

    h_lo_a = arb_from_fraction(h_lo_fr)
    h_hi_a = arb_from_fraction(h_hi_fr)
    base_ball = tr_WC - arb(gamma0) - arb(gamma2) / arb(12) - lam_cost - alp_a * var_a
    q_lo = -alp_a * h_lo_a * h_lo_a + bet_a * h_lo_a
    q_hi = -alp_a * h_hi_a * h_hi_a + bet_a * h_hi_a

    lb_lo_ball = (base_ball + q_lo) / (arb(4) * N_pos)
    lb_hi_ball = (base_ball + q_hi) / (arb(4) * N_pos)
    lb_lo = arb_strict_lower_float(lb_lo_ball)
    lb_hi = arb_strict_lower_float(lb_hi_ball)
    cert_lb = min(lb_lo, lb_hi)
    cert_ball = lb_lo_ball if lb_lo <= lb_hi else lb_hi_ball

    for step in (1, 2, 3, 4, 5):
        h_int_fr = h_lo_fr + (h_hi_fr - h_lo_fr) * Fraction(step, 6)
        h_int_a = arb_from_fraction(h_int_fr)
        lb_int_ball = (base_ball - alp_a * h_int_a * h_int_a + bet_a * h_int_a) / (arb(4) * N_pos)
        require(
            lb_int_ball.is_finite() and bool(lb_int_ball >= arb(cert_lb)),
            f"Leaf {leaf_idx}: interior concavity violation at h={h_int_fr}",
        )

    if check_claimed_lb:
        require("cert_lb_arb_lower" in leaf, f"Leaf {leaf_idx}: missing required field cert_lb_arb_lower")
        claimed = require_finite_float(leaf["cert_lb_arb_lower"], f"leaf[{leaf_idx}].cert_lb_arb_lower")
        require(
            bool(lb_lo_ball >= arb(claimed)) and bool(lb_hi_ball >= arb(claimed)),
            f"Leaf {leaf_idx}: claimed bound {claimed:.16f} exceeds verified 256-bit Arb endpoints "
            f"(floor_lo={arb_floor_decimal_str(lb_lo_ball, 16)}, floor_hi={arb_floor_decimal_str(lb_hi_ball, 16)})",
        )

    return {
        "idx": leaf_idx,
        "n": n,
        "formulation": p["form"],
        "h_lo": p["h_lo_str"],
        "h_hi": p["h_hi_str"],
        "h_lo_fr": h_lo_fr,
        "h_hi_fr": h_hi_fr,
        "min_gershgorin_margin": min_gersh,
        "min_chol_pivot": min_piv,
        "min_gersh_floor7": gersh_fl7,
        "min_chol_floor7": piv_fl7,
        "lb_at_h_lo": lb_lo,
        "lb_at_h_hi": lb_hi,
        "lb_lo_floor12": arb_floor_decimal_str(lb_lo_ball, 12),
        "lb_hi_floor12": arb_floor_decimal_str(lb_hi_ball, 12),
        "cert_lb": cert_lb,
        "cert_lb_floor12": arb_floor_decimal_str(cert_ball, 12),
        "cert_lb_floor16": arb_floor_decimal_str(cert_ball, 16),
        "cert_ball": cert_ball,
        "cert_exact_fr": None,
        "pd_method": "arb256_gershgorin_and_cholesky",
    }


# =============================================================================
# STAGE 1B: PURE-STDLIB EXACT-INTEGER / FRACTION SDP BACKEND (--exact-stdlib)
# =============================================================================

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
    Returns (method_tag, strictly_floored_rel_margin_str).
    """
    d = len(M_int)
    inv_S = 1.0 / float(S)
    M_fl = [[M_int[i][j] * inv_S for j in range(d)] for i in range(d)]

    L0, fail_k, Lpart = _pure_float_cholesky(M_fl)
    if L0 is None:
        # Fast exact-integer disproof witness v^T M_int v <= 0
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
        # Fallback: exact Fraction LDL^T decides definitively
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


def verify_leaf_exact_stdlib(
    leaf: dict,
    leaf_idx: int = 0,
    check_claimed_lb: bool = True,
    pi_bounds: tuple[Fraction, Fraction] | None = None,
    bessel_const_override: int | None = None,
) -> dict:
    """Verify one 1D Bessel exact_u_n3 leaf in 100% pure Python stdlib exact int/Fraction arithmetic."""
    pi_lo, pi_hi = pi_bounds if pi_bounds is not None else compute_certified_pi_bounds()
    p = _parse_and_validate_leaf_fields(leaf, leaf_idx)
    n, m = p["n"], p["m"]
    d = m + 2
    mu, lam, nu = p["mu"], p["lam"], p["nu"]
    alpha, beta = p["alpha"], p["beta"]
    gamma0, gamma1, gamma2 = p["gamma0"], p["gamma1"], p["gamma2"]
    s0, s1 = p["s0"], p["s1"]
    h_lo_fr, h_hi_fr = p["h_lo_fr"], p["h_hi_fr"]

    bess_num = 4 if bessel_const_override is None else int(bessel_const_override)
    require(bess_num == 4, f"Leaf {leaf_idx}: invalid Bessel constant {bess_num} (exact value is 4)")

    mu_fr = [Fraction(x) for x in mu]
    lam_fr = [Fraction(x) for x in lam]
    nu_fr = [Fraction(x) for x in nu]
    alp_fr = Fraction(alpha)
    bet_fr = Fraction(beta)
    g0_fr, g1_fr, g2_fr = Fraction(gamma0), Fraction(gamma1), Fraction(gamma2)
    s0_fr, s1_fr = Fraction(s0), Fraction(s1)

    N_pos = Fraction(0)
    for idx in range(2 * n + 1):
        j = idx - n
        Ij = Fraction(1, 2) if abs(j) == n else Fraction(1)
        if mu_fr[idx] > 0:
            N_pos += mu_fr[idx] * Ij
    require(N_pos > 0, f"Leaf {leaf_idx}: N_pos must be strictly positive")

    # Conservative dyadic lower bound on 4/(pi^2 n^3): since alpha >= 0 and P_wrap >= 0,
    # M(bess_lo) <= M(pi) in Loewner order, so M(bess_lo) > 0 => M(pi) > 0 strictly!
    Q_bess = 1 << 60
    exact_bess_lo = Fraction(bess_num, 1) / (pi_hi * pi_hi * (n ** 3))
    bess_num_q = (exact_bess_lo.numerator * Q_bess) // exact_bess_lo.denominator
    require(Fraction(bess_num_q, Q_bess) <= exact_bess_lo, "Conservative Bessel matrix bound failed")

    all_frs = mu_fr + lam_fr + nu_fr + [alp_fr, bet_fr, g0_fr, g1_fr, g2_fr, s0_fr, s1_fr]
    max_den = max(fr.denominator for fr in all_frs)
    P2 = max(max_den, alp_fr.denominator * Q_bess, bet_fr.denominator) * 4
    S = P2 * (n ** 4)

    def to_int(fr: Fraction) -> int:
        require(S % fr.denominator == 0, "Internal exact scale divisibility failed")
        return fr.numerator * (S // fr.denominator)

    mu_i = [to_int(fr) for fr in mu_fr]
    lam_i = [to_int(fr) for fr in lam_fr]
    nu_i = [to_int(fr) for fr in nu_fr]
    g0_i, g1_i, g2_i = to_int(g0_fr), to_int(g1_fr), to_int(g2_fr)
    s0_i, s1_i = to_int(s0_fr), to_int(s1_fr)

    wh_num = [-2 * (2 * i + 1 - n) for i in range(m)]
    require(S % (alp_fr.denominator * (n ** 4)) == 0, "Internal alpha*wh scale divisibility failed")
    require(S % (alp_fr.denominator * Q_bess) == 0, "Internal alpha*bess scale divisibility failed")
    require(S % (bet_fr.denominator * (n * n)) == 0, "Internal beta*wh scale divisibility failed")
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

    pd_method, rel_fl7 = exact_int_prove_pd(M_int, S, f"leaf[{leaf_idx}] (n={n})")

    # Exact conservative rational evaluation of B(h) using pi_lo < pi (so var_hi > 4/(pi^2 n^2))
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
    var_hi = Fraction(bess_num, 1) / (pi_lo * pi_lo * (n * n))
    base_fr = tr_WC - g0_fr - g2_fr / 12 - lam_cost - alp_fr * var_hi

    lb_lo_fr = (base_fr - alp_fr * h_lo_fr * h_lo_fr + bet_fr * h_lo_fr) / (4 * N_pos)
    lb_hi_fr = (base_fr - alp_fr * h_hi_fr * h_hi_fr + bet_fr * h_hi_fr) / (4 * N_pos)
    cert_fr = lb_lo_fr if lb_lo_fr <= lb_hi_fr else lb_hi_fr
    lb_lo = frac_strict_lower_float(lb_lo_fr)
    lb_hi = frac_strict_lower_float(lb_hi_fr)
    cert_lb = frac_strict_lower_float(cert_fr)

    for step in (1, 2, 3, 4, 5):
        h_int_fr = h_lo_fr + (h_hi_fr - h_lo_fr) * Fraction(step, 6)
        lb_int_fr = (base_fr - alp_fr * h_int_fr * h_int_fr + bet_fr * h_int_fr) / (4 * N_pos)
        require(lb_int_fr >= cert_fr, f"Leaf {leaf_idx}: interior concavity violation at h={h_int_fr}")

    if check_claimed_lb:
        require("cert_lb_arb_lower" in leaf, f"Leaf {leaf_idx}: missing required field cert_lb_arb_lower")
        claimed = require_finite_float(leaf["cert_lb_arb_lower"], f"leaf[{leaf_idx}].cert_lb_arb_lower")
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
        "h_lo": p["h_lo_str"],
        "h_hi": p["h_hi_str"],
        "h_lo_fr": h_lo_fr,
        "h_hi_fr": h_hi_fr,
        "min_gershgorin_margin": float(rel_fl7),
        "min_chol_pivot": float(rel_fl7),
        "min_gersh_floor7": rel_fl7,
        "min_chol_floor7": rel_fl7,
        "lb_at_h_lo": lb_lo,
        "lb_at_h_hi": lb_hi,
        "lb_lo_floor12": frac_floor_decimal_str(lb_lo_fr, 12),
        "lb_hi_floor12": frac_floor_decimal_str(lb_hi_fr, 12),
        "cert_lb": cert_lb,
        "cert_lb_floor12": frac_floor_decimal_str(cert_fr, 12),
        "cert_lb_floor16": frac_floor_decimal_str(cert_fr, 16),
        "cert_ball": None,
        "cert_exact_fr": cert_fr,
        "pd_method": pd_method,
    }


def verify_global_certificate(
    cert_data: dict,
    check_claimed_lb: bool = True,
    exact_stdlib: bool = False,
    pi_bounds: tuple[Fraction, Fraction] | None = None,
) -> dict:
    """Verify full gap-free rational cover of [0, 1] and every leaf (256-bit Arb OR pure-stdlib exact int)."""
    require(isinstance(cert_data, dict), "Certificate root is not a JSON object")
    require("bessel_const_num" in cert_data, "Certificate root missing bessel_const_num")
    bcn = require_strict_int(cert_data["bessel_const_num"], "cert.bessel_const_num")
    require(bcn == 4, f"Certificate header has wrong Bessel constant numerator {bcn} (expected 4)")

    leaves = cert_data.get("leaves")
    require(isinstance(leaves, list) and len(leaves) >= 1, "Empty or missing leaf list")

    cur = Fraction(0)
    for idx, lf in enumerate(leaves):
        require(isinstance(lf, dict), f"Leaf {idx} is not a dict")
        require("h_lo" in lf and "h_hi" in lf, f"Leaf {idx} missing interval endpoints")
        a = parse_rational_strict(lf["h_lo"], f"leaf[{idx}].h_lo")
        b = parse_rational_strict(lf["h_hi"], f"leaf[{idx}].h_hi")
        require(a >= Fraction(0) and b <= Fraction(1), f"Leaf {idx} endpoint outside [0, 1]: [{a}, {b}]")
        require(a == cur, f"Cover gap/overlap at leaf {idx}: expected {cur}, got {a}")
        require(b > a, f"Non-positive interval width at leaf {idx}: [{a}, {b}]")
        cur = b
    require(cur == Fraction(1), f"Cover ends at {cur}, expected 1")

    if exact_stdlib:
        pb = pi_bounds if pi_bounds is not None else compute_certified_pi_bounds()
        verified = [
            verify_leaf_exact_stdlib(lf, leaf_idx=idx, check_claimed_lb=check_claimed_lb, pi_bounds=pb)
            for idx, lf in enumerate(leaves)
        ]
        worst = min(verified, key=lambda r: r["cert_exact_fr"])
        gmin = worst["cert_lb"]
        gfr = worst["cert_exact_fr"]
        outer_leaves = [r for r in verified if r["h_lo_fr"] >= Fraction(6, 1000)]
        require(len(outer_leaves) >= 1 and outer_leaves[0]["h_lo_fr"] == Fraction(6, 1000),
                "Missing exact outer [0.006, 1.000] sub-cover")
        outer_worst = min(outer_leaves, key=lambda r: r["cert_exact_fr"])
        if check_claimed_lb:
            require("global_certified_lb" in cert_data, "Certificate root missing required global_certified_lb")
            claimed_g = require_finite_float(cert_data["global_certified_lb"], "global_certified_lb")
            require(
                gfr >= Fraction(claimed_g) and gmin >= claimed_g,
                f"Claimed global_certified_lb {claimed_g:.16f} exceeds exact rational minimum "
                f"{frac_floor_decimal_str(gfr, 16)}",
            )
        return {
            "num_leaves": len(verified),
            "global_lb": gmin,
            "global_lb_floor12": frac_floor_decimal_str(gfr, 12),
            "global_lb_floor16": frac_floor_decimal_str(gfr, 16),
            "global_ball": None,
            "global_exact_fr": gfr,
            "limiter": worst,
            "outer_0006_lb": outer_worst["cert_lb"],
            "outer_0006_floor12": frac_floor_decimal_str(outer_worst["cert_exact_fr"], 12),
            "outer_0006_floor16": frac_floor_decimal_str(outer_worst["cert_exact_fr"], 16),
            "outer_0006_ball": None,
            "outer_0006_exact_fr": outer_worst["cert_exact_fr"],
            "outer_0006_limiter": outer_worst,
            "leaves": verified,
        }

    flint, _ = _get_arb_deps()
    verified = [verify_leaf_arb(lf, leaf_idx=idx, check_claimed_lb=check_claimed_lb) for idx, lf in enumerate(leaves)]
    worst = min(verified, key=lambda r: r["cert_lb"])
    gmin = worst["cert_lb"]
    gball = worst["cert_ball"]

    outer_leaves = [r for r in verified if r["h_lo_fr"] >= Fraction(6, 1000)]
    require(len(outer_leaves) >= 1 and outer_leaves[0]["h_lo_fr"] == Fraction(6, 1000),
            "Missing exact outer [0.006, 1.000] sub-cover")
    outer_worst = min(outer_leaves, key=lambda r: r["cert_lb"])

    if check_claimed_lb:
        require("global_certified_lb" in cert_data, "Certificate root missing required global_certified_lb")
        claimed_g = require_finite_float(cert_data["global_certified_lb"], "global_certified_lb")
        require(
            bool(gball >= flint.arb(claimed_g)) and gmin >= claimed_g,
            f"Claimed global_certified_lb {claimed_g:.16f} exceeds verified 256-bit Arb minimum "
            f"{arb_floor_decimal_str(gball, 16)}",
        )

    return {
        "num_leaves": len(verified),
        "global_lb": gmin,
        "global_lb_floor12": arb_floor_decimal_str(gball, 12),
        "global_lb_floor16": arb_floor_decimal_str(gball, 16),
        "global_ball": gball,
        "global_exact_fr": None,
        "limiter": worst,
        "outer_0006_lb": outer_worst["cert_lb"],
        "outer_0006_floor12": arb_floor_decimal_str(outer_worst["cert_ball"], 12),
        "outer_0006_floor16": arb_floor_decimal_str(outer_worst["cert_ball"], 16),
        "outer_0006_ball": outer_worst["cert_ball"],
        "outer_0006_exact_fr": None,
        "outer_0006_limiter": outer_worst,
        "leaves": verified,
    }


# =============================================================================
# STAGE 2: SELF-CONTAINED UPPER WITNESSES (EXACT INTEGER + ARB OR PURE-STDLIB)
# =============================================================================

def verify_step_witness_exact(data: dict, claimed_ub: Fraction | None = None, exact_stdlib: bool = False) -> dict:
    """Zero-float exact integer Kronecker verification of piecewise-constant step witness."""
    require(isinstance(data, dict), "Step witness root is not a dict")
    N = require_strict_int(data.get("N"), "step.N")
    D = require_strict_int(data.get("D"), "step.D")
    p = data.get("p")
    require(N >= 2 and D >= 1, f"Invalid step witness N={N}, D={D}")
    require(isinstance(p, list) and len(p) == N, "Step witness p length mismatch")
    require((N * D) % 2 == 0, f"N*D must be even, got {N * D}")
    target = (N * D) // 2

    s_p = 0
    for i, v in enumerate(p):
        iv = require_strict_int(v, f"step.p[{i}]")
        require(0 <= iv <= D, f"step.p[{i}]={iv} outside [0, {D}]")
        s_p += iv
    require(s_p == target, f"Step mass mismatch: sum(p)={s_p} != {target}")

    g = [D - x for x in p]
    B = (N * D * D).bit_length() + 4
    mask = (1 << B) - 1

    def pack(arr: list[int]) -> int:
        if len(arr) == 1:
            return arr[0]
        mid = len(arr) // 2
        return pack(arr[:mid]) | (pack(arr[mid:]) << (mid * B))

    def unpack(val: int, count: int) -> list[int]:
        if count == 1:
            return [val & mask]
        mid = count // 2
        return unpack(val & ((1 << (mid * B)) - 1), mid) + unpack(val >> (mid * B), count - mid)

    S_all = unpack(pack(p[::-1]) * pack(g), 2 * N - 1)
    require(sum(S_all) == target * target, "Step witness Fubini mass identity failed")
    max_S = max(S_all)
    argmax_ks = [idx - (N - 1) for idx, v in enumerate(S_all) if v == max_S]
    for k in argmax_ks[:5]:
        i0, i1 = max(0, -k), min(N, N - k)
        direct = sum(p[i] * g[i + k] for i in range(i0, i1))
        require(direct == max_S, f"Direct integer check failed at k={k}: {direct} != {max_S}")

    ub_frac = Fraction(2 * max_S, N * D * D)
    require("ub_num" in data and "ub_den" in data, "Step witness missing required ub_num/ub_den")
    stored_frac = Fraction(
        require_strict_int(data["ub_num"], "step.ub_num"),
        require_strict_int(data["ub_den"], "step.ub_den"),
    )
    require(ub_frac == stored_frac, f"Step ub mismatch: computed {ub_frac} != stored {stored_frac}")

    ub_ceil12 = frac_ceil_decimal_str(ub_frac, 12)
    ub_ceil16 = frac_ceil_decimal_str(ub_frac, 16)
    computed_ub_hi = frac_strict_upper_float(ub_frac)

    # Actively check stored upper-bound float/string metadata (never allow downward-rounded upper fields!)
    for fkey in ("ub_float_hi", "ub_float"):
        if fkey in data:
            sf = require_finite_float(data[fkey], f"step.{fkey}")
            require(
                Fraction(sf) >= ub_frac and sf >= computed_ub_hi,
                f"Step witness {fkey}={sf!r} is rounded DOWN below exact supremum {ub_frac} (min outward float {computed_ub_hi!r})",
            )
    if "ub_ceil12_str" in data:
        require(
            parse_rational_strict(data["ub_ceil12_str"], "step.ub_ceil12_str") >= ub_frac
            and str(data["ub_ceil12_str"]) == ub_ceil12,
            f"Step witness ub_ceil12_str={data['ub_ceil12_str']!r} mismatch/invalid (expected {ub_ceil12})",
        )
    if "ub_ceil16_str" in data:
        require(
            parse_rational_strict(data["ub_ceil16_str"], "step.ub_ceil16_str") >= ub_frac
            and str(data["ub_ceil16_str"]) == ub_ceil16,
            f"Step witness ub_ceil16_str={data['ub_ceil16_str']!r} mismatch/invalid (expected {ub_ceil16})",
        )
    if claimed_ub is not None:
        require(ub_frac <= claimed_ub, f"Exact step ub {ub_frac} exceeds claimed bound {claimed_ub}")

    h_frac = Fraction(-4 * sum(p[i] * (2 * i + 1 - N) for i in range(N)), N * N * D)
    ub_ball = None if exact_stdlib else arb_from_fraction(ub_frac)
    return {
        "N": N,
        "D": D,
        "max_S": max_S,
        "argmax_ks": argmax_ks,
        "ub_exact_str": f"{ub_frac.numerator}/{ub_frac.denominator}",
        "ub_frac": ub_frac,
        "ub_ball": ub_ball,
        "ub_float_hi": computed_ub_hi,
        "ub_ceil12": ub_ceil12,
        "ub_ceil16": ub_ceil16,
        "h_float": float(h_frac),
    }


def _pwl_exact_integer_cubics(data: dict) -> tuple[int, int, list[int], list[int], list[tuple[int, int, int, int]]]:
    """Validate PWL600 admissibility and compute exact integer cubic coefficients on all 2N shift intervals."""
    require(isinstance(data, dict), "PWL witness root is not a dict")
    N = require_strict_int(data.get("N"), "pwl.N")
    D = require_strict_int(data.get("D"), "pwl.D")
    pl = data.get("pl")
    pr = data.get("pr")
    require(N >= 2 and D >= 1, f"Invalid PWL N={N}, D={D}")
    require(isinstance(pl, list) and isinstance(pr, list) and len(pl) == N and len(pr) == N, "PWL length mismatch")
    target = N * D
    s_tot = 0
    pl_i: list[int] = []
    pr_i: list[int] = []
    for i in range(N):
        vl = require_strict_int(pl[i], f"pwl.pl[{i}]")
        vr = require_strict_int(pr[i], f"pwl.pr[{i}]")
        require(0 <= vl <= D and 0 <= vr <= D, f"PWL entry out of [0, {D}] at {i}: ({vl}, {vr})")
        s_tot += vl + vr
        pl_i.append(vl)
        pr_i.append(vr)
    require(s_tot == target, f"PWL mass mismatch: sum(pl+pr)={s_tot} != {target}")

    a = pl_i
    b = [pr_i[i] - pl_i[i] for i in range(N)]
    ta = [D - pl_i[i] for i in range(N)]
    tb = [-x for x in b]

    def exact_xcorr_signed(u: list[int], v: list[int]) -> list[int]:
        up = [x if x > 0 else 0 for x in u]
        un = [-x if x < 0 else 0 for x in u]
        vp = [x if x > 0 else 0 for x in v]
        vn = [-x if x < 0 else 0 for x in v]
        B = (N * D * D).bit_length() + 4
        mask = (1 << B) - 1

        def pack(arr: list[int]) -> int:
            if len(arr) == 1:
                return arr[0]
            mid = len(arr) // 2
            return pack(arr[:mid]) | (pack(arr[mid:]) << (mid * B))

        def unpack(val: int, count: int) -> list[int]:
            if count == 1:
                return [val & mask]
            mid = count // 2
            return unpack(val & ((1 << (mid * B)) - 1), mid) + unpack(val >> (mid * B), count - mid)

        def mul_u(x_arr: list[int], y_arr: list[int]) -> list[int]:
            if not any(x_arr) or not any(y_arr):
                return [0] * (2 * N - 1)
            return unpack(pack(x_arr[::-1]) * pack(y_arr), 2 * N - 1)

        pp, nn, pn, np_ = mul_u(up, vp), mul_u(un, vn), mul_u(up, vn), mul_u(un, vp)
        out = [0] * (2 * N + 1)
        for idx in range(2 * N - 1):
            out[idx + 1] = pp[idx] + nn[idx] - pn[idx] - np_[idx]
        return out

    Saa = exact_xcorr_signed(a, ta)
    Sab = exact_xcorr_signed(a, tb)
    Sba = exact_xcorr_signed(b, ta)
    Sbb = exact_xcorr_signed(b, tb)

    cubics: list[tuple[int, int, int, int]] = []
    integral_check = 0
    for idx in range(2 * N):
        saa0, saa1 = Saa[idx], Saa[idx + 1]
        sab0, sab1 = Sab[idx], Sab[idx + 1]
        sba0, sba1 = Sba[idx], Sba[idx + 1]
        sbb0, sbb1 = Sbb[idx], Sbb[idx + 1]
        q0 = 6 * saa0 + 3 * sab0 + 3 * sba0 + 2 * sbb0
        q1 = -6 * saa0 - 6 * sba0 - 3 * sbb0 + 6 * saa1 + 6 * sba1
        q2 = -3 * sab0 + 3 * sba0 + 3 * sab1 - 3 * sba1 + 3 * sbb1
        q3 = sbb0 - sbb1

        e0 = q0
        e1 = q0 + q1 + q2 + q3
        if idx == 0:
            require(e0 == 0, f"PWL boundary M(-2) != 0: {e0}")
        if idx == 2 * N - 1:
            require(e1 == 0, f"PWL boundary M(+2) != 0: {e1}")
        if idx + 1 < 2 * N:
            next_q0 = 6 * Saa[idx + 1] + 3 * Sab[idx + 1] + 3 * Sba[idx + 1] + 2 * Sbb[idx + 1]
            require(e1 == next_q0, f"PWL cubic continuity mismatch at idx={idx}: {e1} != {next_q0}")

        integral_check += 12 * q0 + 6 * q1 + 4 * q2 + 3 * q3
        cubics.append((q0, q1, q2, q3))

    require(integral_check == 18 * N * N * D * D, f"PWL Fubini integral mismatch: {integral_check} != {18 * N * N * D * D}")
    return N, D, pl_i, pr_i, cubics


def verify_pwl_witness_exact(
    data: dict,
    claimed_ub_str: str | None = None,
    exact_stdlib: bool = False,
) -> dict:
    """Zero-float exact integer cubic + (256-bit Arb OR pure-stdlib exact rational/isqrt) verification."""
    N, D, pl_i, pr_i, cubics = _pwl_exact_integer_cubics(data)
    denom_int = 3 * N * D * D
    if "denom_int" in data:
        require(require_strict_int(data["denom_int"], "pwl.denom_int") == denom_int, "PWL denom_int mismatch")

    Delta = Fraction(2, N)
    h_frac = Fraction(0)
    for i in range(N):
        ai, bi = Fraction(pl_i[i], D), Fraction(pr_i[i], D)
        h_frac += -2 * Delta * ((i * Delta - 1) * (ai + bi) / 2 + Delta * (ai + 2 * bi) / 6)

    if exact_stdlib:
        # 100% exact Python int/Fraction cubic extremum enclosure using exact isqrt (K = 10^40)
        K = 10 ** 40
        K2 = K * K
        global_lo_fr = Fraction(0)
        global_hi_fr = Fraction(0)
        worst_k = 0
        worst_th = "0"
        n_peaks = 0

        for idx, (q0, q1, q2, q3) in enumerate(cubics):
            e0 = q0
            e1 = q0 + q1 + q2 + q3
            cands: list[tuple[Fraction, Fraction, str]] = [
                (Fraction(e0, 1), Fraction(e0, 1), "0"),
                (Fraction(e1, 1), Fraction(e1, 1), "1"),
            ]
            if q3 == 0:
                if q2 < 0 and 0 < -q1 < -2 * q2:
                    th_fr = Fraction(-q1, 2 * q2)
                    val_fr = Fraction(q0) + th_fr * (Fraction(q1) + th_fr * Fraction(q2))
                    cands.append((val_fr, val_fr, f"{float(th_fr):.8f}"))
                    n_peaks += 1
            else:
                disc4 = q2 * q2 - 3 * q3 * q1
                if disc4 >= 0:
                    r_sq = math.isqrt(disc4 * K2)
                    require(r_sq * r_sq <= disc4 * K2 < (r_sq + 1) * (r_sq + 1), "Internal isqrt bracket failed")
                    sq_lo = Fraction(r_sq, K)
                    sq_hi = Fraction(r_sq + 1, K)
                    base_num = 27 * q3 * q3 * q0 - 9 * q3 * q2 * q1 + 2 * q2 * q2 * q2
                    den27 = 27 * q3 * q3
                    for sgn in (-1, 1):
                        # theta = (-q2 + sgn * sqrt(disc4)) / (3 * q3)
                        if (sgn > 0) == (q3 > 0):
                            th_lo = (Fraction(-q2) + sgn * sq_lo) / (3 * q3)
                            th_hi = (Fraction(-q2) + sgn * sq_hi) / (3 * q3)
                        else:
                            th_lo = (Fraction(-q2) + sgn * sq_hi) / (3 * q3)
                            th_hi = (Fraction(-q2) + sgn * sq_lo) / (3 * q3)
                        # Conservative inclusion: skip ONLY if proven outside (0, 1)
                        if th_hi > 0 and th_lo < 1:
                            # Exact identity: 27 q3^2 P(theta_sgn) = base_num - sgn * 2 * disc4 * sqrt(disc4)
                            if sgn == 1:
                                v_lo = (Fraction(base_num) - 2 * disc4 * sq_hi) / den27
                                v_hi = (Fraction(base_num) - 2 * disc4 * sq_lo) / den27
                            else:
                                v_lo = (Fraction(base_num) + 2 * disc4 * sq_lo) / den27
                                v_hi = (Fraction(base_num) + 2 * disc4 * sq_hi) / den27
                            cands.append((v_lo, v_hi, f"{float((th_lo + th_hi) / 2):.8f}"))
                            n_peaks += 1
            for vlo, vhi, th_s in cands:
                if vhi > global_hi_fr:
                    global_lo_fr = vlo
                    global_hi_fr = vhi
                    worst_k = idx - N
                    worst_th = th_s

        ub_lo_fr = global_lo_fr / denom_int
        ub_hi_fr = global_hi_fr / denom_int
        computed_hi = frac_strict_upper_float(ub_hi_fr)
        computed_lo = frac_strict_lower_float(ub_lo_fr)
        ub_ceil12 = frac_ceil_decimal_str(ub_hi_fr, 12)
        ub_ceil16 = frac_ceil_decimal_str(ub_hi_fr, 16)

        # Actively verify stored ub_arb_hi >= computed_ub_hi & outward bounds!
        require("ub_arb_hi" in data, "PWL witness missing required ub_arb_hi field")
        stored_hi = require_finite_float(data["ub_arb_hi"], "pwl.ub_arb_hi")
        require(
            Fraction(stored_hi) >= ub_hi_fr and stored_hi >= computed_hi,
            f"PWL witness ub_arb_hi={stored_hi!r} is rounded DOWN below exact upper bound "
            f"(computed outward float={computed_hi!r}, exact ceil16={ub_ceil16})",
        )
        if "ub_arb_lo" in data:
            stored_lo = require_finite_float(data["ub_arb_lo"], "pwl.ub_arb_lo")
            require(
                Fraction(stored_lo) <= ub_lo_fr,
                f"PWL witness ub_arb_lo={stored_lo!r} exceeds exact lower bound",
            )
        if "ub_ceil12_str" in data:
            require(
                parse_rational_strict(data["ub_ceil12_str"], "pwl.ub_ceil12_str") >= ub_hi_fr
                and str(data["ub_ceil12_str"]) == ub_ceil12,
                f"PWL witness ub_ceil12_str={data['ub_ceil12_str']!r} mismatch (expected {ub_ceil12})",
            )
        if "ub_ceil16_str" in data:
            require(
                parse_rational_strict(data["ub_ceil16_str"], "pwl.ub_ceil16_str") >= ub_hi_fr
                and str(data["ub_ceil16_str"]) == ub_ceil16,
                f"PWL witness ub_ceil16_str={data['ub_ceil16_str']!r} mismatch (expected {ub_ceil16})",
            )
        if claimed_ub_str is not None:
            c_fr = parse_rational_strict(claimed_ub_str, "claimed_pwl_ub")
            require(ub_hi_fr <= c_fr, f"PWL exact ub {ub_ceil16} exceeds claimed {claimed_ub_str}")

        return {
            "N": N,
            "D": D,
            "ub_ball": None,
            "ub_lo_fr": ub_lo_fr,
            "ub_hi_fr": ub_hi_fr,
            "ub_arb_lo": computed_lo,
            "ub_arb_hi": computed_hi,
            "ub_ceil12": ub_ceil12,
            "ub_ceil16": ub_ceil16,
            "worst_k": worst_k,
            "worst_theta": worst_th,
            "n_interior_peaks": n_peaks,
            "h_float": float(h_frac),
        }

    # Default 256-bit Arb mode
    flint, _ = _get_arb_deps()
    flint.ctx.prec = 256
    arb = flint.arb

    global_hi = arb(0)
    worst_k = 0
    worst_th = "0"
    n_peaks = 0

    for idx, (q0, q1, q2, q3) in enumerate(cubics):
        e0 = q0
        e1 = q0 + q1 + q2 + q3
        cand = [(arb(e0), "0"), (arb(e1), "1")]
        if q3 == 0:
            if q2 < 0 and 0 < -q1 < -2 * q2:
                th_a = arb(-q1) / arb(2 * q2)
                cand.append((arb(q0) + th_a * (arb(q1) + th_a * arb(q2)), f"{float(th_a.mid()):.8f}"))
                n_peaks += 1
        else:
            disc4 = q2 * q2 - 3 * q3 * q1
            if disc4 >= 0:
                sq = arb(disc4).sqrt()
                a0, a1, a2, a3 = arb(q0), arb(q1), arb(q2), arb(q3)
                for sgn in (-1, 1):
                    th_a = (-a2 + arb(sgn) * sq) / arb(3 * q3)
                    if not bool(th_a <= arb(0)) and not bool(th_a >= arb(1)):
                        cand.append((a0 + th_a * (a1 + th_a * (a2 + th_a * a3)), f"{float(th_a.mid()):.8f}"))
                        n_peaks += 1
        for val_a, th_s in cand:
            require(val_a.is_finite(), "Non-finite PWL cubic candidate value")
            if val_a.upper() > global_hi.upper():
                global_hi = val_a
                worst_k = idx - N
                worst_th = th_s

    ub_ball = global_hi / arb(denom_int)
    require(ub_ball.is_finite(), "Non-finite PWL upper bound Arb ball")
    computed_hi = arb_strict_upper_float(ub_ball)
    computed_lo = arb_strict_lower_float(ub_ball)
    ub_ceil12 = arb_ceil_decimal_str(ub_ball, 12)
    ub_ceil16 = arb_ceil_decimal_str(ub_ball, 16)

    # Actively verify stored ub_arb_hi >= computed_ub_hi in 256-bit Arb (closes Blocker 3!)
    require("ub_arb_hi" in data, "PWL witness missing required ub_arb_hi field")
    stored_hi = require_finite_float(data["ub_arb_hi"], "pwl.ub_arb_hi")
    require(
        bool(ub_ball <= arb(stored_hi)) and stored_hi >= computed_hi,
        f"PWL witness ub_arb_hi={stored_hi!r} is rounded DOWN below verified 256-bit Arb upper bound "
        f"(computed outward float={computed_hi!r}, ball={ub_ball})",
    )
    if "ub_arb_lo" in data:
        stored_lo = require_finite_float(data["ub_arb_lo"], "pwl.ub_arb_lo")
        require(
            bool(ub_ball >= arb(stored_lo)),
            f"PWL witness ub_arb_lo={stored_lo!r} exceeds verified 256-bit Arb lower bound (ball={ub_ball})",
        )
    if "ub_ceil12_str" in data:
        require(
            bool(ub_ball <= arb_from_fraction(parse_rational_strict(data["ub_ceil12_str"], "pwl.ub_ceil12_str")))
            and str(data["ub_ceil12_str"]) == ub_ceil12,
            f"PWL witness ub_ceil12_str={data['ub_ceil12_str']!r} mismatch (expected {ub_ceil12})",
        )
    if "ub_ceil16_str" in data:
        require(
            bool(ub_ball <= arb_from_fraction(parse_rational_strict(data["ub_ceil16_str"], "pwl.ub_ceil16_str")))
            and str(data["ub_ceil16_str"]) == ub_ceil16,
            f"PWL witness ub_ceil16_str={data['ub_ceil16_str']!r} mismatch (expected {ub_ceil16})",
        )
    if claimed_ub_str is not None:
        c_fr = parse_rational_strict(claimed_ub_str, "claimed_pwl_ub")
        require(bool(ub_ball <= arb_from_fraction(c_fr)), f"PWL ub {ub_ball} exceeds claimed {claimed_ub_str}")

    return {
        "N": N,
        "D": D,
        "ub_ball": ub_ball,
        "ub_lo_fr": None,
        "ub_hi_fr": None,
        "ub_arb_lo": computed_lo,
        "ub_arb_hi": computed_hi,
        "ub_ceil12": ub_ceil12,
        "ub_ceil16": ub_ceil16,
        "worst_k": worst_k,
        "worst_theta": worst_th,
        "n_interior_peaks": n_peaks,
        "h_float": float(h_frac),
    }


# =============================================================================
# STAGE 3: TIGHTENED STRUCTURED MANUSCRIPT / README / LEAN PARITY CHECK
# =============================================================================

def _strip_lean_comments(src: str) -> str:
    """Remove Lean block (`/- ... -/`, nested) and line (`-- ...`) comments without losing line breaks."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            elif src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def verify_prose_and_lean_parity(
    root: Path,
    sdp_res: dict,
    step_res: dict,
    pwl_res: dict,
    bracket_width_ceil12: str,
    margin_pwl_floor12: str,
) -> None:
    ms = (root / "MANUSCRIPT.md").read_text(encoding="utf-8")
    rd = (root / "README.md").read_text(encoding="utf-8")
    ln_raw = (root / "lean" / "Erdos36V2Certified.lean").read_text(encoding="utf-8")
    pf_raw = (root / "lean" / "Erdos36V2Certified_planted_fail.lean").read_text(encoding="utf-8")

    g_fl12 = sdp_res["global_lb_floor12"]
    g_fl16 = sdp_res["global_lb_floor16"]
    o_fl12 = sdp_res["outer_0006_floor12"]
    o_fl16 = sdp_res["outer_0006_floor16"]
    pwl_c12 = pwl_res["ub_ceil12"]
    pwl_c16 = pwl_res["ub_ceil16"]
    stp_c12 = step_res["ub_ceil12"]
    stp_c16 = step_res["ub_ceil16"]
    stp_num_s = str(step_res["ub_frac"].numerator)
    stp_den_s = str(step_res["ub_frac"].denominator)

    # 1. Required exact strings in BOTH MANUSCRIPT.md and README.md
    required_both = [
        ("global 12-dec floor", g_fl12),
        ("global 16-dec floor", g_fl16),
        ("outer 12-dec floor", o_fl12),
        ("outer 16-dec floor", o_fl16),
        ("PWL600 12-dec ceiling", pwl_c12),
        ("PWL600 16-dec ceiling", pwl_c16),
        ("Step1200 12-dec ceiling", stp_c12),
        ("Step1200 16-dec ceiling", stp_c16),
        ("Step1200 exact numerator", stp_num_s),
        ("Step1200 exact denominator", stp_den_s),
        ("bracket width 12-dec ceiling", bracket_width_ceil12),
        ("localization margin 12-dec floor", margin_pwl_floor12),
    ]
    for label, txt in [("MANUSCRIPT.md", ms), ("README.md", rd)]:
        for desc, tok in required_both:
            require(tok in txt, f"Missing required {desc} ({tok}) in {label}")
        require("1.0000" not in txt, f"Forbidden rounded-up diagnostic '1.0000' found in {label}")

    # 2. Title line check in MANUSCRIPT.md
    ms_title = ms.splitlines()[0] if ms.splitlines() else ""
    require(g_fl12 in ms_title and pwl_c12 in ms_title, f"MANUSCRIPT.md title missing exact bracket ({g_fl12}, {pwl_c12})")

    # 3. Exhaustive outward-rounding token scan in MANUSCRIPT.md & README.md (rejects all 4 counterfeit classes!)
    # Strip explicit Arb ball enclosures `[0.380... \pm ...]` / `[0.380... +/- ...]` so ball midpoints don't collide
    ball_rx = re.compile(r"\[0\.\d+(?:\\ldots|\.\.\.)?\s*(?:\\pm|\+/-)\s*[^\]]+\]")
    g_fl12_fr, g_fl16_fr = Fraction(g_fl12), Fraction(g_fl16)
    o_fl12_fr, o_fl16_fr = Fraction(o_fl12), Fraction(o_fl16)
    pwl_c12_fr, pwl_c16_fr = Fraction(pwl_c12), Fraction(pwl_c16)
    stp_c12_fr, stp_c16_fr = Fraction(stp_c12), Fraction(stp_c16)
    w_c12_fr = Fraction(bracket_width_ceil12)
    m_fl12_fr = Fraction(margin_pwl_floor12)

    for label, raw_txt in [("MANUSCRIPT.md", ms), ("README.md", rd)]:
        txt = ball_rx.sub("[ARB_BALL]", raw_txt)
        for m in re.finditer(r"(?<![\d.])(0\.\d{12,16})(?![\d.])", txt):
            tok = m.group(1)
            ndig = len(tok) - 2
            val = Fraction(tok)
            # Global lower-bound neighborhood (exclude Leaf 0 h_hi 0.380623426...)
            if tok.startswith("0.380623402"):
                lim = g_fl12_fr if ndig == 12 else g_fl16_fr
                require(val <= lim, f"Forbidden rounded-up global LB token {tok} > {lim} in {label}")
            # Outer [0.006, 1.000] lower-bound neighborhood
            elif tok.startswith("0.380884317"):
                lim = o_fl12_fr if ndig == 12 else o_fl16_fr
                require(val <= lim, f"Forbidden rounded-up outer LB token {tok} > {lim} in {label}")
            # PWL600 upper-bound neighborhood
            elif tok.startswith("0.38087162229"):
                lim = pwl_c12_fr if ndig == 12 else pwl_c16_fr
                require(val >= lim, f"Forbidden rounded-down PWL600 UB token {tok} < {lim} in {label}")
            # Step1200 upper-bound neighborhood
            elif tok.startswith("0.38087162231"):
                lim = stp_c12_fr if ndig == 12 else stp_c16_fr
                require(val >= lim, f"Forbidden rounded-down Step1200 UB token {tok} < {lim} in {label}")
            # Bracket width neighborhood
            elif tok.startswith("0.000248219"):
                require(val >= w_c12_fr, f"Forbidden rounded-down bracket width token {tok} < {bracket_width_ceil12} in {label}")
            # Localization margin neighborhood
            elif tok.startswith("0.000012695"):
                require(val <= m_fl12_fr, f"Forbidden rounded-up localization margin token {tok} > {margin_pwl_floor12} in {label}")

    # 4. Exact 17-leaf ledger table row parity in MANUSCRIPT.md
    row_rx = re.compile(
        r"^\|\s*`(\d+)`\s*\|\s*`(\d+)`\s*\|\s*`\[([^,\]]+),\s*([^\]]+)\]`\s*\|\s*`>=\s*([0-9.]+)`\s*\|\s*`>=\s*([0-9.]+)`\s*\|"
        r"\s*(?:\*\*)?`([0-9.]+)`(?:\*\*)?\s*\|\s*`([0-9.]+)`\s*\|\s*(?:\*\*)?`([0-9.]+)`(?:\*\*)?[^|]*\|\s*(?:\*\*)?`([0-9.]+)`(?:\*\*)?\s*\|$"
    )
    table_rows: dict[int, tuple[str, ...]] = {}
    for line in ms.splitlines():
        mm = row_rx.match(line.strip())
        if mm:
            idx = int(mm.group(1))
            require(idx not in table_rows, f"Duplicate ledger row for Leaf {idx} in MANUSCRIPT.md")
            table_rows[idx] = mm.groups()
    require(len(table_rows) == sdp_res["num_leaves"], f"MANUSCRIPT.md ledger has {len(table_rows)} rows, expected {sdp_res['num_leaves']}")
    for r in sdp_res["leaves"]:
        idx = r["idx"]
        require(idx in table_rows, f"Missing MANUSCRIPT.md ledger row for Leaf {idx}")
        _, n_s, hlo_s, hhi_s, g_s, c_s, flo_s, fhi_s, c12_s, c16_s = table_rows[idx]
        require(int(n_s) == r["n"], f"MANUSCRIPT.md Leaf {idx} n mismatch: {n_s} != {r['n']}")
        require(parse_rational_strict(hlo_s, "ms.h_lo") == r["h_lo_fr"], f"MANUSCRIPT.md Leaf {idx} h_lo mismatch")
        require(parse_rational_strict(hhi_s, "ms.h_hi") == r["h_hi_fr"], f"MANUSCRIPT.md Leaf {idx} h_hi mismatch")
        require(Fraction(0) < Fraction(g_s) < Fraction(1), f"MANUSCRIPT.md Leaf {idx} invalid Gershgorin floor {g_s}")
        require(Fraction(0) < Fraction(c_s) < Fraction(1), f"MANUSCRIPT.md Leaf {idx} invalid Cholesky floor {c_s}")
        require(flo_s == r["lb_lo_floor12"], f"MANUSCRIPT.md Leaf {idx} floor_lo mismatch: {flo_s} != {r['lb_lo_floor12']}")
        require(fhi_s == r["lb_hi_floor12"], f"MANUSCRIPT.md Leaf {idx} floor_hi mismatch: {fhi_s} != {r['lb_hi_floor12']}")
        require(c12_s == r["cert_lb_floor12"], f"MANUSCRIPT.md Leaf {idx} cert_floor12 mismatch: {c12_s} != {r['cert_lb_floor12']}")
        require(c16_s == r["cert_lb_floor16"], f"MANUSCRIPT.md Leaf {idx} cert_floor16 mismatch: {c16_s} != {r['cert_lb_floor16']}")

    # 5. Comment-stripped Lean declaration parity & static proof-escape check (zero comment-matching!)
    ln_code = _strip_lean_comments(ln_raw)
    pf_code = _strip_lean_comments(pf_raw)
    for lfile, lcode in [("Erdos36V2Certified.lean", ln_code), ("Erdos36V2Certified_planted_fail.lean", pf_code)]:
        esc = LEAN_ESCAPE_RX.search(lcode)
        if esc is not None:
            raise VerificationError(f"Forbidden Lean proof escape {esc.group(0)!r} in lean/{lfile}")

    lean_def_pins = [
        ("globalLbFloor12", str(int(Fraction(g_fl12) * 10**12))),
        ("outer0006LbFloor12", str(int(Fraction(o_fl12) * 10**12))),
        ("pwl600UbCeil12", str(int(Fraction(pwl_c12) * 10**12))),
        ("step1200UbCeil12", str(int(Fraction(stp_c12) * 10**12))),
        ("step1200Num", stp_num_s),
        ("step1200Den", stp_den_s),
    ]
    for dname, expected_int in lean_def_pins:
        pat = re.compile(rf"^\s*def\s+{re.escape(dname)}\s*:\s*Int\s*:=\s*{re.escape(expected_int)}\s*$", re.M)
        require(
            pat.search(ln_code) is not None,
            f"Lean module missing exact non-comment definition `def {dname} : Int := {expected_int}`",
        )

    print("  [Stage 3 Parity] PASS: Computed <-> MANUSCRIPT.md (17-row ledger + outward scan) <-> README.md <-> Lean defs verified", flush=True)


# =============================================================================
# STAGE 4: 18 BUILT-IN PLANTED NEGATIVE CONTROLS (ALL MUST RAISE VerificationError)
# =============================================================================

def run_planted_negative_controls(
    cert_data: dict,
    sdp_res: dict,
    step_data: dict,
    step_res: dict,
    pwl_data: dict,
    pwl_res: dict,
    exact_stdlib: bool = False,
    pi_bounds: tuple[Fraction, Fraction] | None = None,
) -> list[dict]:
    controls: list[dict] = []

    def check_leaf(lf: dict, idx: int) -> dict:
        if exact_stdlib:
            return verify_leaf_exact_stdlib(lf, leaf_idx=idx, pi_bounds=pi_bounds)
        return verify_leaf_arb(lf, leaf_idx=idx)

    def expect_reject(cid: str, desc: str, fn) -> None:
        try:
            fn()
        except VerificationError as exc:
            controls.append({"id": cid, "desc": desc, "rejected": True, "reason": str(exc)})
            print(f"    [PASS] Planted Control {cid} rejected: {exc}", flush=True)
            return
        raise VerificationError(f"Planted control {cid} ({desc}) was NOT rejected!")

    asym_idx = max(
        range(len(cert_data["leaves"])),
        key=lambda i: abs(float(cert_data["leaves"][i]["lb_at_h_hi"]) - float(cert_data["leaves"][i]["lb_at_h_lo"])),
    )

    # NC01: Gap in [0, 1] cover (drop leaf 1)
    c01 = copy.deepcopy(cert_data)
    c01["leaves"].pop(1)
    expect_reject("NC01", "Gap in [0, 1] cover (dropped leaf 1)", lambda: verify_global_certificate(c01, exact_stdlib=exact_stdlib, pi_bounds=pi_bounds))

    # NC02: Malformed rational endpoint string
    c02 = copy.deepcopy(cert_data)
    c02["leaves"][0]["h_lo"] = "not_a_number"
    expect_reject("NC02", "Malformed rational endpoint string h_lo='not_a_number'", lambda: verify_global_certificate(c02, exact_stdlib=exact_stdlib, pi_bounds=pi_bounds))

    # NC03: Dropped endpoint (claim max(lb_lo, lb_hi) instead of min)
    c03 = copy.deepcopy(cert_data["leaves"][asym_idx])
    c03["cert_lb_arb_lower"] = max(float(c03["lb_at_h_lo"]), float(c03["lb_at_h_hi"]))
    expect_reject("NC03", "Dropped concave endpoint (claimed max endpoint)", lambda: check_leaf(c03, asym_idx))

    # NC04: Negative concavity parameter alpha < 0
    c04 = copy.deepcopy(cert_data["leaves"][0])
    c04["alpha"] = -0.05
    expect_reject("NC04", "Negative concavity parameter alpha = -0.05", lambda: check_leaf(c04, 0))

    # NC05: Large negative eigenvalue perturbation (gamma0 -= 0.05)
    c05 = copy.deepcopy(cert_data["leaves"][-1])
    c05["gamma0"] = float(c05["gamma0"]) - 0.05
    expect_reject("NC05", "Negative LMI eigenvalue perturbation (gamma0 -= 0.05)", lambda: check_leaf(c05, len(cert_data["leaves"]) - 1))

    # NC06: Surgical tiny diagonal drop (-5e-9 uniform shift on Leaf 0 pushing min_eig < 0)
    c06 = copy.deepcopy(cert_data["leaves"][0])
    c06["gamma0"] = float(c06["gamma0"]) - 5e-9
    c06["gamma2"] = float(c06["gamma2"]) - 5e-9
    c06["lam"] = [max(0.0, float(x) - 5e-9) for x in c06["lam"]]
    expect_reject("NC06", "Surgical -5e-9 diagonal drop on Leaf 0", lambda: check_leaf(c06, 0))

    # NC07: Wrong Bessel constant numerator (2 instead of 4)
    c07 = copy.deepcopy(cert_data["leaves"][0])
    c07["bessel_const_num"] = 2
    expect_reject("NC07", "Wrong Bessel constant header (2 instead of 4)", lambda: check_leaf(c07, 0))

    # NC08: Inflated bound omitting 4/(pi^2 n^2) Bessel variance penalty
    c08 = copy.deepcopy(cert_data["leaves"][0])
    n0 = int(c08["n"])
    alpha0 = float(c08["alpha"])
    c08["cert_lb_arb_lower"] = float(c08["cert_lb_arb_lower"]) + alpha0 * (4.0 / (math.pi**2 * n0 * n0)) / 4.0
    expect_reject("NC08", "Inflated bound omitting 4/(pi^2 n^2) Bessel variance term", lambda: check_leaf(c08, 0))

    # NC09: Tampered mu[n] += 0.05
    c09 = copy.deepcopy(cert_data["leaves"][-1])
    n_last = int(c09["n"])
    c09["mu"][n_last] = float(c09["mu"][n_last]) + 0.05
    expect_reject("NC09", "Tampered lag weight mu[n] += 0.05", lambda: check_leaf(c09, len(cert_data["leaves"]) - 1))

    # NC10: Sign-flipped h endpoint (h_lo = "-0.007")
    c10 = copy.deepcopy(cert_data["leaves"][0])
    c10["h_lo"] = "-0.007"
    expect_reject("NC10", "Sign-flipped negative endpoint h_lo = -0.007", lambda: check_leaf(c10, 0))

    # NC11: Negative box multiplier lam[0] = -1e-4
    c11 = copy.deepcopy(cert_data["leaves"][0])
    c11["lam"][0] = -1e-4
    expect_reject("NC11", "Negative box multiplier lam[0] = -1e-4", lambda: check_leaf(c11, 0))

    # NC12: Claiming rounded-up 12-decimal display bound (+1e-12 above strict 12-dec floor)
    fl12 = Fraction(sdp_res["global_lb_floor12"])
    rounded_up_12 = float(fl12 + Fraction(1, 10**12))
    c12 = copy.deepcopy(cert_data["leaves"][0])
    c12["cert_lb_arb_lower"] = rounded_up_12
    expect_reject("NC12", f"Claiming rounded-up 12-dec bound {rounded_up_12:.12f} > strict floor {sdp_res['global_lb_floor12']}", lambda: check_leaf(c12, 0))

    # NC13: Missing required claimed bound field with check_claimed_lb=True (fail-closed)
    c13 = copy.deepcopy(cert_data)
    del c13["global_certified_lb"]
    expect_reject("NC13", "Missing required global_certified_lb field (fail-closed)", lambda: verify_global_certificate(c13, check_claimed_lb=True, exact_stdlib=exact_stdlib, pi_bounds=pi_bounds))

    # NC14: Non-finite NaN injection in LMI parameter
    c14 = copy.deepcopy(cert_data["leaves"][-1])
    c14["gamma0"] = float("nan")
    expect_reject("NC14", "Non-finite NaN injection in gamma0", lambda: check_leaf(c14, len(cert_data["leaves"]) - 1))

    # NC15a/b/c/d: Corrupted upper witness masses, false rounded-down upper claim, AND downward-rounded ub_arb_hi!
    c15a = copy.deepcopy(step_data)
    idx_s = next(i for i, v in enumerate(c15a["p"]) if 0 < int(v) < int(c15a["D"]))
    c15a["p"][idx_s] = int(c15a["p"][idx_s]) - 1
    expect_reject("NC15a", f"Corrupted Step1200 mass (p[{idx_s}] -= 1)", lambda: verify_step_witness_exact(c15a, exact_stdlib=exact_stdlib))

    c15b = copy.deepcopy(pwl_data)
    idx_p = next(i for i, v in enumerate(c15b["pl"]) if 0 < int(v) < int(c15b["D"]))
    c15b["pl"][idx_p] = int(c15b["pl"][idx_p]) - 1
    expect_reject("NC15b", f"Corrupted PWL600 mass (pl[{idx_p}] -= 1)", lambda: verify_pwl_witness_exact(c15b, exact_stdlib=exact_stdlib))

    false_pwl_ub = str(Fraction(pwl_res["ub_ceil12"]) - Fraction(1, 10**12))
    expect_reject("NC15c", f"False rounded-down PWL600 upper claim {false_pwl_ub}", lambda: verify_pwl_witness_exact(pwl_data, claimed_ub_str=false_pwl_ub, exact_stdlib=exact_stdlib))

    c15d = copy.deepcopy(pwl_data)
    c15d["ub_arb_hi"] = math.nextafter(float(pwl_res["ub_arb_hi"]), -math.inf)
    expect_reject("NC15d", f"Downward-rounded PWL600 stored ub_arb_hi={c15d['ub_arb_hi']!r}", lambda: verify_pwl_witness_exact(c15d, exact_stdlib=exact_stdlib))

    return controls


# =============================================================================
# STAGE 5: PINNED ZERO-MATHLIB LEAN 4.34.1 COMPILE, trustLevel=0 REPLAY, & PLANTED FAIL
# =============================================================================

def _lookup_explicit_path(path_str: str) -> str | None:
    p = Path(path_str)
    if p.is_file():
        return str(p.resolve())
    if not p.is_absolute() and os.sep not in path_str and "/" not in path_str:
        w = shutil.which(path_str)
        if w and Path(w).is_file():
            return str(Path(w).resolve())
    return None


def _check_lean_version_strict(resolved: str, source_label: str) -> tuple[str, str]:
    try:
        proc = subprocess.run([resolved, "--version"], capture_output=True, text=True, encoding="utf-8", errors="replace", check=False)
    except OSError as exc:
        raise VerificationError(f"{source_label} failed to execute ({resolved}): {exc}") from exc
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    ver = combined.splitlines()[0] if combined else ""
    if proc.returncode != 0 or "Lean" not in ver or EXPECTED_LEAN_VERSION not in ver:
        raise VerificationError(
            f"{source_label} is not Lean {EXPECTED_LEAN_VERSION} "
            f"(rc={proc.returncode}, version={ver!r}, path={resolved})"
        )
    return resolved, ver


def locate_lean_4341(explicit: str | None) -> tuple[str, str]:
    # B4 fail-closed: explicit --lean or LEAN_BIN NEVER falls back to ~/.elan or ambient PATH!
    if explicit is not None:
        resolved = _lookup_explicit_path(explicit)
        require(resolved is not None, f"--lean binary not found (fail-closed, no fallback): {explicit!r}")
        return _check_lean_version_strict(resolved, "--lean")
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin is not None and env_bin != "":
        resolved = _lookup_explicit_path(env_bin)
        require(resolved is not None, f"LEAN_BIN binary not found (fail-closed, no fallback): {env_bin!r}")
        return _check_lean_version_strict(resolved, "LEAN_BIN")

    candidates: list[Path] = []
    home = Path.home()
    for rel in (
        f".elan/toolchains/leanprover--lean4---v{EXPECTED_LEAN_VERSION}/bin/lean.exe",
        f".elan/toolchains/leanprover--lean4---v{EXPECTED_LEAN_VERSION}/bin/lean",
        ".elan/bin/lean.exe",
        ".elan/bin/lean",
    ):
        candidates.append(home / rel)
    w = shutil.which("lean")
    if w:
        candidates.append(Path(w))

    seen: set[str] = set()
    for cand in candidates:
        if not cand.is_file():
            continue
        cstr = str(cand.resolve())
        if cstr in seen:
            continue
        seen.add(cstr)
        try:
            proc = subprocess.run([cstr, "--version"], capture_output=True, text=True, encoding="utf-8", errors="replace", check=False)
        except OSError:
            continue
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        ver = combined.splitlines()[0] if combined else ""
        if proc.returncode == 0 and "Lean" in ver and EXPECTED_LEAN_VERSION in ver:
            return cstr, ver
    raise VerificationError(f"Pinned Lean {EXPECTED_LEAN_VERSION} binary not found (pass --lean or set LEAN_BIN)")


def verify_lean_4341(explicit_lean: str | None) -> dict:
    lean_bin, ver_str = locate_lean_4341(explicit_lean)
    lean_dir = str(Path(lean_bin).resolve().parent)
    print(f"  [Stage 5 Lean] LEAN_VERSION_OK ({ver_str})", flush=True)

    with tempfile.TemporaryDirectory(prefix="gcy_p41_v2_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for name in ("Erdos36V2Certified.lean", "Erdos36V2Certified_planted_fail.lean", "CheckReplay.lean"):
            shutil.copyfile(LEAN_DIR / name, tmp / name)

        # Prepend resolved lean binary parent to PATH so Lean.findSysroot works on clean machines
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)
        old_path = env.get("PATH", "")
        env["PATH"] = f"{lean_dir}{os.pathsep}{old_path}" if old_path else lean_dir

        comp = subprocess.run(
            [
                lean_bin, "-R", str(tmp), "-DwarningAsError=true",
                "-o", str(tmp / "Erdos36V2Certified.olean"),
                str(tmp / "Erdos36V2Certified.lean"),
            ],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(comp.returncode == 0, f"Lean compile failed (rc={comp.returncode}): {comp.stdout}\n{comp.stderr}")
        require((comp.stdout + comp.stderr).strip() == "",
                f"Lean compile emitted unexpected output: {comp.stdout}\n{comp.stderr}")
        print("  [Stage 5 Lean] LEAN_COMPILE_OK (0 errors, 0 warnings)", flush=True)

        rep = subprocess.run(
            [lean_bin, "--run", str(tmp / "CheckReplay.lean"), "Erdos36V2Certified", *LEAN_TARGETS],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(rep.returncode == 0, f"CheckReplay failed (rc={rep.returncode}): {rep.stdout}\n{rep.stderr}")
        require("Classical.choice" not in rep.stdout, f"Unexpected Classical.choice -- {rep.stdout}")

        out_lines = [ln.strip() for ln in rep.stdout.splitlines() if ln.strip()]
        replay_lines = [ln for ln in out_lines if ln.startswith("KERNEL_REPLAY_OK")]
        require(len(replay_lines) == 1, f"Missing KERNEL_REPLAY_OK -- {rep.stdout}")
        rl = replay_lines[0]
        expected_summary = (
            f"KERNEL_REPLAY_OK module=Erdos36V2Certified constants={EXPECTED_LEAN_CONSTANTS} "
            f"targets={len(LEAN_TARGETS)} localDefs={len(PINNED_LEAN_HELPER_DEFS)} classicalChoice=0 trustLevel=0"
        )
        require(rl == expected_summary, f"Unexpected replay summary: got {rl!r}, expected {expected_summary!r}")

        empty_cnt = 0
        constructive_cnt = 0
        for decl_name, exact_ax_set, expected_type_sha in LEAN_TARGETS_SPEC:
            prefix = f"DECL_OK {decl_name} axioms=["
            matched = [ln for ln in out_lines if ln.startswith(prefix) and ln.endswith("]")]
            require(len(matched) == 1, f"Missing DECL_OK line for {decl_name}")
            inner = matched[0][len(prefix):-1].strip()
            actual_axs = set() if not inner else {x.strip() for x in inner.split(",")}
            # B4+: exact axiom set equality (==), not subset (<=)
            require(
                actual_axs == exact_ax_set,
                f"Exact axiom set mismatch for {decl_name}: got {sorted(actual_axs)}, expected {sorted(exact_ax_set)}",
            )
            if len(exact_ax_set) == 0:
                empty_cnt += 1
            else:
                constructive_cnt += 1

            # B3: Pin exact canonical (levelParams, Expr) type SHA-256 (blocks `: True := trivial` spoofing)
            tprefix = f"DECL_TYPE {decl_name} "
            tmatched = [ln for ln in out_lines if ln.startswith(tprefix)]
            require(len(tmatched) == 1, f"Missing DECL_TYPE line for {decl_name}")
            canon_type = tmatched[0][len(tprefix):]
            actual_type_sha = hashlib.sha256(canon_type.encode("utf-8")).hexdigest()
            require(
                actual_type_sha == expected_type_sha,
                f"Pinned kernel Expr type mismatch for {decl_name}: got {actual_type_sha} != {expected_type_sha}",
            )

        # B3+: Pin exact canonical (kind, levelParams, type, value) SHA-256 for ALL 41 local non-theorem helper definitions
        seen_local: dict[str, str] = {}
        for ln in out_lines:
            if ln.startswith("LOCAL_DECL "):
                parts = ln.split(" ", 2)
                require(len(parts) == 3, f"Malformed LOCAL_DECL line: {ln[:120]!r}")
                lname, lcanon = parts[1], parts[2]
                require(lname not in seen_local, f"Duplicate LOCAL_DECL for {lname}")
                seen_local[lname] = hashlib.sha256(lcanon.encode("utf-8")).hexdigest()
        require(
            set(seen_local.keys()) == set(PINNED_LEAN_HELPER_DEFS.keys()),
            f"Local definition set mismatch: extra={sorted(set(seen_local) - set(PINNED_LEAN_HELPER_DEFS))}, "
            f"missing={sorted(set(PINNED_LEAN_HELPER_DEFS) - set(seen_local))}",
        )
        for lname, expected_helper in PINNED_LEAN_HELPER_DEFS.items():
            helper_sha = seen_local[lname]
            require(
                helper_sha == expected_helper,
                f"Pinned local helper value mismatch for {lname}: got {helper_sha} != {expected_helper}",
            )

        print(
            f"  [Stage 5 Lean] {rl} "
            f"({empty_cnt} axioms=[], {constructive_cnt} exact [Quot.sound, propext], "
            f"{len(LEAN_TARGETS_SPEC)}/{len(LEAN_TARGETS_SPEC)} types + {len(PINNED_LEAN_HELPER_DEFS)}/{len(PINNED_LEAN_HELPER_DEFS)} helper defs pinned)",
            flush=True,
        )

        plant = subprocess.run(
            [lean_bin, "-R", str(tmp), str(tmp / "Erdos36V2Certified_planted_fail.lean")],
            cwd=str(tmp), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
        )
        require(plant.returncode != 0, "Planted Lean negative controls compiled unexpectedly with exit 0")
        p_out = plant.stdout + "\n" + plant.stderr
        refuted = len(re.findall(r"Tactic `decide` proved that the proposition", p_out))
        require(
            refuted == EXPECTED_LEAN_PLANTED_REFUTATIONS,
            f"Expected {EXPECTED_LEAN_PLANTED_REFUTATIONS} Lean planted controls refuted by decide, saw {refuted}:\n{p_out}",
        )
        for goal_tok in EXPECTED_LEAN_PLANTED_GOALS:
            require(
                goal_tok in p_out,
                f"Planted Lean output missing expected decide-refuted goal {goal_tok!r}:\n{p_out}",
            )
        require("unknown identifier" not in p_out and "expected token" not in p_out,
                f"Planted Lean file failed with syntax/identifier error instead of genuine decide refutation:\n{p_out}")
        print(f"  [Stage 5 Lean] PLANTED_LEAN_CONTROLS_REJECTED_OK ({refuted}/{EXPECTED_LEAN_PLANTED_REFUTATIONS} goals genuinely refuted by decide, exit={plant.returncode})", flush=True)
        return {
            "version": ver_str,
            "replay_line": rl,
            "constants": EXPECTED_LEAN_CONSTANTS,
            "targets": len(LEAN_TARGETS),
            "pinned_types_verified": len(LEAN_TARGETS_SPEC),
            "pinned_local_defs_verified": len(PINNED_LEAN_HELPER_DEFS),
            "empty_axioms": empty_cnt,
            "constructive_partA": constructive_cnt,
            "planted_refuted": refuted,
        }


# =============================================================================
# MAIN ENTRY POINT
# =============================================================================

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Standalone zero-assert offline verifier for gcy-p41-erdos36-v2."
    )
    ap.add_argument("--cert", default=None, help="Optional alternate SDP certificate JSON path")
    ap.add_argument("--report", default=None, help="Opt-in JSON verification report output path (default: zero disk writes)")
    ap.add_argument("--exact-stdlib", action="store_true", help="Zero-dependency pure-Python stdlib exact int/Fraction mode (no python-flint, no numpy)")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4.34.1 compile/replay stage")
    ap.add_argument("--skip-controls", action="store_true", help="Skip built-in planted negative controls")
    ap.add_argument("--lean", default=None, help="Explicit path to pinned Lean 4.34.1 binary (fails closed if invalid)")
    args = ap.parse_args()

    t_total_start = time.perf_counter()
    py_mode = "python -O -I" if not __debug__ else "python -I"
    backend = "exact-stdlib (pure Python int/Fraction, zero third-party deps)" if args.exact_stdlib else "256-bit Arb (python-flint + numpy)"
    print(f"Verifying bundle: gcy-p41-erdos36-v2 ({py_mode} | backend={backend})", flush=True)

    timings: dict[str, float] = {}

    # Stage 0: Zero asserts + exact manifest + SHA-256
    t0 = time.perf_counter()
    n_asserts = check_zero_asserts()
    n_sealed = check_manifest_and_sha256(ROOT)
    timings["integrity_s"] = time.perf_counter() - t0
    print(
        f"  [Stage 0 Integrity] PASS ({timings['integrity_s']:.2f}s): AST_ASSERTS={n_asserts} | "
        f"exact {len(EXPECTED_BUNDLE_FILES)} files / {len(EXPECTED_BUNDLE_DIRS)} dirs | SHA256_OK ({n_sealed}/{n_sealed})",
        flush=True,
    )

    pi_bounds = compute_certified_pi_bounds() if args.exact_stdlib else None

    # Stage 1: Global 1D Bessel Random-Offset Exact-u SDP
    t1 = time.perf_counter()
    cert_path = Path(args.cert) if args.cert else (DATA_DIR / "cert_global_1d_bessel_v2.json")
    require(cert_path.is_file(), f"Certificate file not found: {cert_path}")
    cert_data = json.loads(cert_path.read_text(encoding="utf-8"))
    sdp_res = verify_global_certificate(cert_data, check_claimed_lb=True, exact_stdlib=args.exact_stdlib, pi_bounds=pi_bounds)
    timings["arb_lower_s"] = time.perf_counter() - t1
    stage1_tag = "exact Python int/Fraction, ZERO float proof" if args.exact_stdlib else "256-bit Arb, ZERO shift, Gershgorin + Cholesky"
    print(
        f"  [Stage 1 Global 1D SDP] PASS ({timings['arb_lower_s']:.2f}s | {sdp_res['num_leaves']} leaves | {stage1_tag}):\n"
        f"    Global lower bound (strict 12-dec floor):       c >= {sdp_res['global_lb_floor12']} "
        f"(strict 16-dec floor {sdp_res['global_lb_floor16']}, limiter leaf {sdp_res['limiter']['idx']}, "
        f"n={sdp_res['limiter']['n']}, h in [{sdp_res['limiter']['h_lo']}, {sdp_res['limiter']['h_hi']}])\n"
        f"    Outer [0.006, 1.000] bound (strict 12-dec floor): >= {sdp_res['outer_0006_floor12']} "
        f"(strict 16-dec floor {sdp_res['outer_0006_floor16']})",
        flush=True,
    )
    for r in sdp_res["leaves"]:
        if args.exact_stdlib:
            diag_str = f"ExactIntDD>={r['min_gersh_floor7']}"
        else:
            diag_str = f"Gersh>={r['min_gersh_floor7']} | Chol>={r['min_chol_floor7']}"
        print(
            f"      Leaf {r['idx']:2d} | n={r['n']:3d} | [{r['h_lo']:>6s}, {r['h_hi']:>6s}] | "
            f"{diag_str} | floor_lo={r['lb_lo_floor12']} | floor_hi={r['lb_hi_floor12']} | cert_floor={r['cert_lb_floor12']}",
            flush=True,
        )

    # Stage 2: Self-Contained Upper Witnesses + Minimizer Localization Corollary
    t2 = time.perf_counter()
    pwl_data = json.loads((DATA_DIR / "upper_pwl_dg1_n600.json").read_text(encoding="utf-8"))
    step_data = json.loads((DATA_DIR / "upper_step_n1200.json").read_text(encoding="utf-8"))
    pwl_res = verify_pwl_witness_exact(pwl_data, exact_stdlib=args.exact_stdlib)
    step_res = verify_step_witness_exact(step_data, exact_stdlib=args.exact_stdlib)

    if args.exact_stdlib:
        margin_pwl_fr = sdp_res["outer_0006_exact_fr"] - pwl_res["ub_hi_fr"]
        margin_step_fr = sdp_res["outer_0006_exact_fr"] - step_res["ub_frac"]
        require(margin_pwl_fr > 0 and margin_step_fr > 0,
                "Minimizer localization separation failed: outer [0.006, 1.000] LB does not strictly exceed upper witnesses")
        bracket_width_fr = pwl_res["ub_hi_fr"] - sdp_res["global_exact_fr"]
        bracket_width_ceil12 = frac_ceil_decimal_str(bracket_width_fr, 12)
        margin_pwl_floor12 = frac_floor_decimal_str(margin_pwl_fr, 12)
    else:
        flint, _ = _get_arb_deps()
        margin_pwl = sdp_res["outer_0006_ball"] - pwl_res["ub_ball"]
        margin_step = sdp_res["outer_0006_ball"] - step_res["ub_ball"]
        require(
            margin_pwl.is_finite() and bool(margin_pwl > flint.arb(0))
            and margin_step.is_finite() and bool(margin_step > flint.arb(0)),
            "Minimizer localization separation failed: outer [0.006, 1.000] LB does not strictly exceed upper witnesses",
        )
        bracket_width_ball = pwl_res["ub_ball"] - sdp_res["global_ball"]
        bracket_width_ceil12 = arb_ceil_decimal_str(bracket_width_ball, 12)
        margin_pwl_floor12 = arb_floor_decimal_str(margin_pwl, 12)

    timings["upper_witnesses_s"] = time.perf_counter() - t2
    pwl_backend_lbl = "exact int/isqrt" if args.exact_stdlib else "256-bit Arb"
    print(
        f"  [Stage 2 Upper Witnesses] PASS ({timings['upper_witnesses_s']:.2f}s):\n"
        f"    PWL600 (600-piece degree-1 cubic, {pwl_backend_lbl}): c <= {pwl_res['ub_ceil12']} "
        f"(strict 16-dec ceil {pwl_res['ub_ceil16']}, ub_arb_hi={pwl_res['ub_arb_hi']!r}, peaks={pwl_res['n_interior_peaks']})\n"
        f"    Step1200 (1200-step exact rational Kronecker):      c <= {step_res['ub_ceil12']} "
        f"(strict 16-dec ceil {step_res['ub_ceil16']}, exact={step_res['ub_exact_str']})\n"
        f"    Self-contained bracket (strict outward):            [{sdp_res['global_lb_floor12']}, {pwl_res['ub_ceil12']}] "
        f"(width <= {bracket_width_ceil12})\n"
        f"    Outer [0.006, 1.000] - PWL600 margin:               >= {margin_pwl_floor12} > 0 "
        f"==> every admissible f with Omega(f) <= {sdp_res['outer_0006_floor16']} satisfies |h(f)| < 0.006",
        flush=True,
    )

    # Stage 3: Tightened Structured Parity Check (skipped if --cert points outside bundle)
    t3 = time.perf_counter()
    if args.cert is None:
        verify_prose_and_lean_parity(ROOT, sdp_res, step_res, pwl_res, bracket_width_ceil12, margin_pwl_floor12)
    timings["parity_s"] = time.perf_counter() - t3

    # Stage 4: 18 Built-in Planted Negative Controls
    controls: list[dict] = []
    t4 = time.perf_counter()
    if not args.skip_controls:
        print("  [Stage 4 Planted Negative Controls]", flush=True)
        controls = run_planted_negative_controls(
            cert_data, sdp_res, step_data, step_res, pwl_data, pwl_res,
            exact_stdlib=args.exact_stdlib, pi_bounds=pi_bounds,
        )
        timings["planted_controls_s"] = time.perf_counter() - t4
        print(f"  [Stage 4 Planted Negative Controls] PASS ({timings['planted_controls_s']:.2f}s): {len(controls)}/{len(controls)} rejected cleanly", flush=True)
    else:
        timings["planted_controls_s"] = 0.0

    # Stage 5: Optional Lean 4.34.1 verification
    lean_info = None
    t5 = time.perf_counter()
    if not args.skip_lean:
        lean_info = verify_lean_4341(args.lean)
        timings["lean_s"] = time.perf_counter() - t5
    else:
        timings["lean_s"] = 0.0

    elapsed = time.perf_counter() - t_total_start
    timings["total_s"] = elapsed

    lean_t_str = f"{timings['lean_s']:.2f}s" if not args.skip_lean else "skipped"
    ctrl_t_str = f"{timings['planted_controls_s']:.2f}s" if not args.skip_controls else "skipped"
    print(
        f"  [Timings] integrity={timings['integrity_s']:.2f}s | lower_sdp={timings['arb_lower_s']:.2f}s | "
        f"upper_witnesses={timings['upper_witnesses_s']:.2f}s | parity={timings['parity_s']:.2f}s | "
        f"planted_controls={ctrl_t_str} | lean={lean_t_str} | total={timings['total_s']:.2f}s",
        flush=True,
    )

    if args.report:
        rep_obj = {
            "status": "ALL_BUNDLE_CHECKS_PASSED" if not args.skip_lean else "PYTHON_STAGES_PASSED",
            "backend": "exact-stdlib" if args.exact_stdlib else "arb-256",
            "optimize_flag": sys.flags.optimize,
            "isolated_flag": sys.flags.isolated,
            "ast_asserts": n_asserts,
            "elapsed_s": elapsed,
            "timings_s": timings,
            "num_leaves": sdp_res["num_leaves"],
            "global_lb_floor12": sdp_res["global_lb_floor12"],
            "global_lb_floor16": sdp_res["global_lb_floor16"],
            "outer_0006_floor12": sdp_res["outer_0006_floor12"],
            "outer_0006_floor16": sdp_res["outer_0006_floor16"],
            "pwl600_ub_ceil12": pwl_res["ub_ceil12"],
            "pwl600_ub_ceil16": pwl_res["ub_ceil16"],
            "pwl600_ub_arb_hi": pwl_res["ub_arb_hi"],
            "step1200_ub_ceil12": step_res["ub_ceil12"],
            "step1200_ub_exact": step_res["ub_exact_str"],
            "bracket_width_ceil12": bracket_width_ceil12,
            "localization_margin_floor12": margin_pwl_floor12,
            "controls_passed": len(controls),
            "lean": lean_info,
        }
        Path(args.report).write_text(json.dumps(rep_obj, indent=2) + "\n", encoding="utf-8")

    tag = "PYTHON_STAGES_PASSED" if args.skip_lean else "ALL_BUNDLE_CHECKS_PASSED"
    print(
        f"\n{tag} (backend={'exact-stdlib' if args.exact_stdlib else 'arb-256'}, "
        f"optimize={sys.flags.optimize}, isolated={sys.flags.isolated}, "
        f"ast_asserts={n_asserts}, leaves={sdp_res['num_leaves']}, controls={len(controls)}/{len(controls)}, "
        f"global_floor12={sdp_res['global_lb_floor12']}, ub_ceil12={pwl_res['ub_ceil12']}, t={elapsed:.2f}s)",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationError as err:
        print(f"VERIFICATION_FAILED: {err}", file=sys.stderr)
        raise SystemExit(1)
