# Erdős Problem #36 (Minimum Overlap Constant $C_{1b}$) — Exact Rational Upper Bound Certificate

**Author:** J. P. Samar (`jsamar`)  
**Date:** 2026-11-27

## Latest Record Certificate (`c1b_37632/`, `N = 37,632`, `D = 10^15`)

- **Exact rational upper bound:**
  $$C_{1b} \le \frac{477745309083403621075297261602751}{1254400000000000000000000000000000} = 0.38085563543000926425007753635423389\ldots$$
- **Rounded up (16 digits):** `0.3808556354300093*`
- **Resolution & denominator:** $N = 37{,}632$ equal cells on $[0, 2)$, exact integer heights $q_i \in [0, D]$ with $D = 10^{15}$ and exact mass $\sum_{i=0}^{N-1} q_i = \frac{N}{2} D$ ($\int_0^2 h(x)\,dx = 1$ identically).
- **Peak shift:** $s = -\frac{4570}{18816} = -\frac{2285}{9408}$.
- **SHA-256 (`c1b_37632/construction.json`):** `6774603bb6bfad95afab6b4b35c26acafa6fbccdfc0bd5c58513ca686eea2bb3`
- **Improvements:**
  - Strictly improves on merged `[A2026]` (`0.380858550316...`) by **$-2.915 \times 10^{-6}$**.
  - Strictly improves on open PR #414 (`Hallllllll`, `0.380856012589...`) by **$-3.772 \times 10^{-7}$**.
  - Strictly improves on open PR #419 (`willk30`, `0.38085563543005381796...`) by **$-4.455 \times 10^{-14}$** in 100% exact rational arithmetic.

### Method & Attribution
Refines Will Kirschenman's `N = 18,816` certificate (`willk30`, PR #419 on `teorth/optimizationproblems`, which built on `Hallllllll` PR #414 and Atris Labs `[A2026]`) at doubled resolution $N = 37{,}632$ using an **Exact-$t$-Elimination Augmented Lagrangian + Non-Monotone Birgin–Martínez–Raydan Spectral Projected Gradient** solver in FP64 on GPU, followed by exact mass-preserving largest-remainder integer rounding over $D = 10^{15}$.

### Independent Zero-Float Verification (< 1 second)
```bash
cd c1b_37632
sha256sum -c SHA256SUMS
python3 verify.py construction.json --negative-controls
```
`verify.py` uses **zero floating-point arithmetic**: it verifies $0 \le q_i \le D$, exact mass $\sum q_i = ND/2$, exact all-shift convolution via byte-aligned Kronecker arbitrary-precision integer multiplication, the exact global conservation identity $\sum_m T_m = (ND/2)^2$, an independent $O(N)$ direct integer sum at the maximizing shift, and 3 negative-control tampering checks.

---

## Archived Earlier Certificate (Root Directory, `N = 114,688`)
The root directory retains our earlier `[A2026]` refinement (`0.38085855030570385560...`, $N = 114{,}688$, referenced in closed PR #416) for provenance.
