# Erdős Problem #36 (Minimum Overlap Constant $C_{1b}$) — Double Crown Exact Certificates

**Author:** J. P. Samar (`jsamar`)  
**Date:** 2026-11-28  
**Proven Double-Crown Window:** $0.380627002529^* \le C_{1b} \le 0.3808556354299993^*$  
**Certified Gap:** $G = U - L = 0.0002286329$ (`0.0600%`)

---

## 1. Latest Lower Bound Certificate (`c1b_lower_n340_tri/`, Leaf 0 `n = 340` + 554 3-Point Metric Triangle Cuts)
- **Certified global lower bound (strict 12-dec floor):** **`0.380627002529*`** *(first certified lower bound past `0.380627`)*
- **Strict 16-dec floor:** `0.3806270025299964`
- **SHA-256 (`c1b_lower_n340_tri/cert_global_tri_n340.json`):** `6eb2e64735f976b7...` (full hash in `c1b_lower_n340_tri/SHA256SUMS`)
- **Method & Attribution (`CC-BY-4.0`):** Strengthens the sole global-limiter Leaf 0 (`[0.000, 0.0015]`) of the 17-leaf 1D Bessel random-offset exact-$u$ SDP framework (Sonny, PR #430, Zenodo `10.5281/zenodo.24592093`, `CC-BY-4.0`) with **554 exact multilinear 3-point Metric Triangle Inequality cuts** ($s_{ij}\tilde{u}_i\tilde{u}_j + s_{jk}\tilde{u}_j\tilde{u}_k + s_{ik}\tilde{u}_i\tilde{u}_k \ge -1$ for $1 \le i < j < k \le n-1$ and $s_{ij}s_{jk}s_{ik} = +1$, valid for ALL measurable $f: [-1,1] \to [0,1]$ since multilinear minima on $[-1,1]^3$ occur at corners $\{-1,+1\}^3$) at $n = 340$ (full unrestricted $343 \times 343$ PSD matrix $M_0 \succ 0$ solved via symmetry-reduced `CVXOPT` on 72-core NVIDIA Grace Hopper), paired with Leaves `1..16` (`[0.0015, 1.000]`, reused verbatim under `CC-BY-4.0` from PR #430).
- **Improvements:** $+7.257 \times 10^{-7}$ over our own $n = 400$ 1D Bessel record (`0.3806262768556953`), $+3.600 \times 10^{-6}$ over PR #430 (`0.3806234027168730`), $+3.571 \times 10^{-5}$ over PR #420, $+1.622 \times 10^{-3}$ over merged `[W2022]`.

### Independent Zero-Float Verification (< 2 seconds)
```bash
cd c1b_lower_n340_tri
sha256sum -c SHA256SUMS
python3 verify_lower.py cert_global_tri_n340.json --negative-controls
```
`verify_lower.py` uses **zero floating-point arithmetic** and zero third-party packages (Python 3 stdlib only): it checks every triangle cut's interior index bounds, sign product $+1$, and non-negative weight, proves $M_\ell \succ 0$ on all 17 leaves via exact integer Cholesky-Gershgorin, verifies gap-free `[0, 1]` rational tiling, and passes 5 planted negative controls (inflated bound, non-PD tampering, invalid sign product $-1$, illegal boundary index $i=0$, and negative cut weight).

---

## 2. Latest Upper Bound Certificate (`c1b_75264/`, `N = 75,264`, `D = 10^15`)
- **Exact rational upper bound:**
  $$C_{1b} \le \frac{4777453090833910465782899096267999}{12544000000000000000000000000000000} = 0.38085563542999923993804999173054838\ldots$$
- **Rounded up (16 digits):** `0.3808556354299993*`
- **Resolution & denominator:** $N = 75{,}264$ equal cells on $[0, 2)$, exact integer heights $q_i \in [0, D]$ with $D = 10^{15}$ and exact mass $\sum_{i=0}^{N-1} q_i = \frac{N}{2} D$ ($\int_0^2 h(x)\,dx = 1$ identically).
- **Peak shift:** $s = \frac{12796}{37632}$.
- **SHA-256 (`c1b_75264/construction.json`):** `46257856563ce0fee3b124f94b04e966d04c79369ec00cd3979bef383e98ab4f`
- **Improvements (100% exact rational arithmetic):**
  - Strictly improves on our own `N = 37,632` PR #429 (`0.3808556354300093*`) by **$-1.002 \times 10^{-14}$**.
  - Strictly improves on open PR #419 (`willk30`, `0.3808556354300538...`) by **$-5.458 \times 10^{-14}$**.
  - Strictly improves on open PR #414 (`Hallllllll`) by **$-3.772 \times 10^{-7}$** and merged `[A2026]` by **$-2.915 \times 10^{-6}$**.

### Independent Zero-Float Verification (< 3 seconds)
```bash
cd c1b_75264
sha256sum -c SHA256SUMS
python3 verify.py construction.json --negative-controls
```

---

## Archived Earlier Certificates
- `c1b_lower_n400/`: Earlier $n = 400$ 1D Bessel SDP lower bound (`0.380626276855*`).
- `c1b_37632/`: Earlier $N = 37{,}632$ upper bound (`0.3808556354300093*`).
- Root directory: Earlier `[A2026]` refinement (`N = 114,688`, closed PR #416).
