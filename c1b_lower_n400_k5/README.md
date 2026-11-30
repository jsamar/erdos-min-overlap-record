# Erdős Problem #36 ($C_{1b}$) Zero-Float Verification Suite

Standalone **pure Python 3 standard-library** exact integer/rational verification suite (`Fraction`, `int`, `Decimal`, `json`, `hashlib`, `math.lcm`). Contains **zero `assert` statements** and runs safely under `python -O -I` from any working directory.

## Modules

| File | Role |
|---|---|
| `verify.py` | Exact UB step-function witness verifier (Kronecker convolution + independent $O(N)$ check + strict integer parsing + negative controls) |
| `verify_lower.py` | Unified auto-dispatching CLI for all LB certificate formats (17-leaf base, 17-leaf `tri`/cuts, single-leaf, 21+ leaf Idea-4) |
| `verify_bundle_upstream.py` | Upstream PR #430 exact-stdlib & Arb verifier core (integer Cholesky-Gershgorin + `Fraction` $LDL^T$ fallback, Machin $\pi$) |
| `verify_lower_base.py` | 17-leaf `exact_u_n3` base global LB verifier |
| `verify_lower_tri.py` | Single-leaf and global LB verifier for `tri_cuts` & modular cuts |
| `verify_lower_c1_rlt_tri.py` | Single-leaf modular cut verifier (`rlt_cuts`, `tri_cuts`, `wb_tri_cuts`, `wb_rlt_cuts`, `boundary_rlt_cuts`, `k5_cuts`, `wb_k5_cuts`, legacy `c1` or `c1`-free mode, `exact_u_random_offset_1d_bessel_wrapped_v2`) |
| `verify_global_c1_rlt_tri.py` | Global multi-leaf verifier for `c1` subleaves + outer `h`-leaves (`exact_u_n3`, `tri`, `cuts`, `wrapped_v2`) |
| `test_cuts_unit.py` | Fast pure-stdlib unit test suite (AST zero-assert check, UB hardening, all 7 cut families, `wb_k5_cuts` matrix/pointwise oracle, `math.lcm` rational weights) |

## CLI Reference

```bash
# Upper Bound witness verification
python -O -I verify.py <path/to/construction.json> --negative-controls

# Unified Lower Bound verification (auto-dispatches all schemas)
python -O -I verify_lower.py <path/to/cert.json> --negative-controls

# Direct module entry points
python -O -I verify_lower_base.py <path/to/cert_base.json> --negative-controls
python -O -I verify_lower_tri.py <path/to/cert_tri.json> --negative-controls
python -O -I verify_lower_c1_rlt_tri.py <path/to/leaf.json> --negative-controls
python -O -I verify_global_c1_rlt_tri.py <path/to/cert_global.json> --negative-controls

# Fast unit tests
python -O -I test_cuts_unit.py
```

## Cutting-Plane JSON Schema Specification

All cut weights `w >= 0` may be finite non-boolean floats, integers, or exact rational strings (e.g. `"1/300"`). All indices and signs must be strict integers (`bool` rejected). Unknown leaf keys containing `"cut"` (e.g., `wb_k5_cuts_fake`, `tri_cuts_v2`, `magic_cut_test`, `cuts_extra`) fail closed across all modes, and global certificates enforce `num_leaves == len(leaves)` (strict integer) when `num_leaves` is present.

- **`rlt_cuts`**: `[i, j, si, sj, w]` with `1 <= i < j <= n - 1`, `si, sj in {-1, +1}`.
  Valid inequality: $(1 + s_i z_i)(1 + s_j z_j) \ge 0$. Cost subtracted from `base_fr`: $w$.
- **`tri_cuts`**: `[i, j, k, sij, sjk, sik, w]` with `1 <= i < j < k <= n - 1`, signs in `{-1, +1}`, `sij * sjk * sik == +1`.
  Valid inequality: $1 + s_{ij} z_i z_j + s_{jk} z_j z_k + s_{ik} z_i z_k \ge 0$. Cost: $w$.
- **`wb_tri_cuts`**: `[sb, i, j, sbi, sbj, sij, w]` with `sb in {-1, +1}`, `1 <= i < j <= n - 1`, `sbi * sbj * sij == +1`.
  Uses $|z_0(u) + s_b z_n(u)| \le (1-u) + u = 1$. Cost: $w$.
- **`wb_rlt_cuts`**: `[sb, i, s1, s2, w]` with `sb, s1, s2 in {-1, +1}`, `1 <= i <= n - 1`.
  Valid inequality: $(1 + s_1(z_0 + s_b z_n))(1 + s_2 z_i) \ge 0$. Cost: $w$.
- **`boundary_rlt_cuts`**: `[a, b, sgn, w]` with `sgn in {-1, +1}` and strictly one of:
  - `(a == 0 and b == n)`: $\frac{1}{6} + \mathrm{sgn}\cdot U_{0,n} \ge 0$, cost $\frac{1}{6} w$.
  - `(a == 0 and 1 <= b <= n - 1)` or `(1 <= a <= n - 1 and b == n)`: $\frac{1}{2} + \mathrm{sgn}\cdot U_{a,b} \ge 0$, cost $\frac{1}{2} w$.
- **`k5_cuts`**: `[v0, v1, v2, v3, v4, b0, b1, b2, b3, b4, w]` with `1 <= v0 < v1 < v2 < v3 < v4 <= n - 1`, `bp in {-1, +1}`.
  Valid multilinear $K_5$ pentagonal inequality: $2 + \sum_{0 \le p < q \le 4} b_p b_q z_{v_p} z_{v_q} \ge 0$.
  Subtracts `0.5 * bp * bq * w` from all 10 off-diagonal `(vp, vq)` entries and `2 * w` from `base_fr`.
- **`wb_k5_cuts`**: `[sb, v1, v2, v3, v4, bw, b1, b2, b3, b4, w]` with `sb, bw, bp in {-1, +1}`, `1 <= v1 < v2 < v3 < v4 <= n - 1` (`n >= 5` when non-empty).
  Using $b(u) = z_0(u) + s_b z_n(u) \in [-1, 1]$ pointwise ($|z_0| \le 1-u$, $|z_n| \le u$), valid wrapped-boundary $K_5$ pentagonal inequality:
  $2 + \sum_{p=1}^4 b_w b_p (U_{0, v_p} + s_b U_{n, v_p}) + \sum_{1 \le p < q \le 4} b_p b_q U_{v_p, v_q} \ge 0$.
  Subtracts `0.5 * bw * bp * w` from `(0, vp)`, `0.5 * bw * bp * sb * w` from `(n, vp)`, `0.5 * bp * bq * w` from `(vp, vq)` (all 14 distinct off-diagonal pairs, symmetrized), and `2 * w` from `base_fr`. Supported on `exact_u_random_offset_1d_bessel_wrapped_v2` as well as `exact_u_random_offset_1d_bessel_cuts`, `exact_u_random_offset_1d_bessel_metric_triangle`, `exact_u_random_offset_1d_bessel_c1_rlt_triangle`, and `exact_u_n3`.

### Note on Legacy `c1` Branching & Legacy `n=380` Idea-4 Header
When `formulation == "exact_u_random_offset_1d_bessel_c1_rlt_triangle"` with `alpha_c1 > 0` or `beta_c1 != 0`, `verify_lower_c1_rlt_tri.py` preserves baseline parity while emitting a `[WARNING]` on `stderr` noting the $O(1/n)$ phase-shift and Bessel variance gap identified in Phase 1. New certificates should use `c1`-free mode (`exact_u_random_offset_1d_bessel_cuts`, or `alpha_c1 == 0, beta_c1 == 0`).

Note: the legacy `c1b_lower_n380_idea4/cert_global_c1_rlt_tri_n380.json` archive carries a stale header `"num_leaves": 17` alongside 21 `leaves` entries (5 `c1` subleaves + 16 outer leaves) and is therefore rejected fail-closed by global `num_leaves == len(leaves)` validation (while individual leaves still verify via `verify_lower_c1_rlt_tri.py`).
