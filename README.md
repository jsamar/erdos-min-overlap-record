# Erdős Problem #36 (Minimum Overlap Constant $C_{1b}$) — Double Crown Exact Certificates

**Author:** J. P. Samar (`jsamar`)  
**Date:** 2026-11-30 (UTC) / 2026-11-29 (EST)  
**Proven Double-Crown Window:** $0.3806331159581849^* \le C_{1b} \le 0.3808556354299966^*$  
**Certified Gap:** $G = U - L = 0.0002225195$ (`0.0584%`)

---

## 1. Latest Lower Bound Certificate (`c1b_lower_n400_k5/`, Leaf 0 `n = 400`, Pure-$h$ + 5-Point $K_5$ Cuts)
- **Certified global lower bound (strict 12-dec floor):** **`0.380633115958*`**
- **Strict 16-dec floor:** `0.3806331159581849` (`global_certified_lb`: `0.38063311595818494`, 35-dec: `0.38063311595818496156444693191235826`)
- **SHA-256 (`c1b_lower_n400_k5/cert_global_pure_h_v1.json`):** `8f7c5936e6bebabf99a5b9992d99282d1c5a58924075134234f448def466331c`
- **Method & Attribution (`CC-BY-4.0`):** Pure-$h$ (`c1`-free) 17-leaf 1D Bessel random-offset SDP on $h(f) \in [0, 1]$ (reusing Leaves `1..16` `[0.0015, 1.000]` under `CC-BY-4.0` from Sonny, Zenodo `10.5281/zenodo.24592093`, PR #430), upgrading the sole global-limiter Leaf 0 (`[0, 0.0015]`) to $n = 400$ with **1,950 interior 3-point metric triangle cuts**, **3,024 wrapped-boundary $(z_0 \pm z_n)$ triangle cuts**, **129 boundary RLT cuts**, and **870 interior 5-point $K_5$ hypermetric cuts** ($\sum_{1 \le a < b \le 5} s_a s_b \tilde{u}_{i_a}\tilde{u}_{i_b} \ge -2$ for $s \in \{-1, +1\}^5$). Solved via direct 64-bit `CVXOPT` sparse `chol2` factorization on NVIDIA Grace Hopper (`scgh002`), with exact integer Cholesky–Gershgorin verification (`rel_margin >= 0.9999735` on Leaf 0 and `>= 0.9945813` across all 17 leaves).
- **Improvements:**
  - **$+1.341 \times 10^{-6}$** over Sonny PR #469 (`0.3806317749207069`).
  - **$+4.741 \times 10^{-6}$** over our earlier pure-$h$ `c1b_lower_n400_deep/` (`0.3806283749813575`).
  - **$+6.839 \times 10^{-6}$** over our `c1b_lower_n400/` baseline (`0.3806262768556953`) and **$+9.713 \times 10^{-6}$** over Sonny PR #430 (`0.3806234027168730`).
- **Soundness / Erratum Note on `c1b_lower_n380_idea4/` (`v2.5.0`):** Subsequent independent audit identified that the `1/n^2` midpoint-quadrature variance constant assumed for $c_1 = \frac{1}{2}\int_{-1}^1 \cos(\pi x) u(x)\,dx$ in `c1b_lower_n380_idea4/` (`v2.5.0`) underestimated the worst-case step-function quadrature error. The current `c1b_lower_n400_k5/` certificate (`v2.6.0`) removes $c_1$ completely (`alpha_c1 = 0`, `beta_c1 = 0`, pure $h(f)$ Lemma 3 only) and strictly surpasses both `v2.5.0` (`+3.886e-6`) and PR #469 (`+1.341e-6`) with 100% sound exact verification.

### Independent Zero-Float Verification (< 2.5 seconds)
```bash
cd c1b_lower_n400_k5
sha256sum -c SHA256SUMS
python3 -O -I verify_lower.py cert_global_pure_h_v1.json --negative-controls
python3 -O -I test_cuts_unit.py
```
`verify_lower.py` uses **zero floating-point arithmetic** and zero third-party packages (Python 3 stdlib only, zero `assert` statements), checks gap-free `[0, 1]` rational tiling across all 17 leaves, validates every triangle, wrapped-boundary, boundary RLT, and 5-point $K_5$ cut, certifies $M_\ell \succ 0$ via exact integer Cholesky–Gershgorin, and passes 56+2 planted negative controls.

---

## 2. Latest Upper Bound Certificate (`c1b_150528/`, `N = 150,528`, `D = 10^16`)
- **Exact rational upper bound:**
  $$C_{1b} \le \frac{1433235927250162986761214138846759091}{3763200000000000000000000000000000000} = 0.38085563542999654197523760067143895\ldots$$
- **Rounded up (16 digits):** `0.3808556354299966*` (16-dec floor: `0.3808556354299965`)
- **Resolution & denominator:** $N = 150{,}528$ equal cells on $[0, 2)$, exact integer heights $q_i \in [0, D]$ with $D = 10^{16}$ and exact mass $\sum_{i=0}^{N-1} q_i = \frac{N}{2} D$ ($\int_0^2 h(x)\,dx = 1$ identically).
- **Peak shift:** $k = 181{,}743$, $s = \frac{1951}{4704}$.
- **SHA-256 (`c1b_150528/construction.json`):** `ae9d7cd6bf70e2de54c47e4aaf7fc7386e65985f0e6e120ec1cafbae1aaaffd4`
- **Method & Improvements (100% exact rational arithmetic):** Refined from `c1b_75264/` ($N = 75{,}264$) via exact-$t$ SLP + continuous free-knot pocket polish and 2,306 exact integer Kronecker swaps:
  - Strictly improves on our `c1b_75264/` (`0.3808556354299993*`, PR #429) by **$-2.698 \times 10^{-15}$**.
  - Strictly improves on our `c1b_37632/` (`0.3808556354300093*`) by **$-1.272 \times 10^{-14}$**.
  - Strictly improves on `willk30` PR #419 (`0.3808556354300539*`) by **$-5.728 \times 10^{-14}$** and `Hallllllll` PR #414 by **$-3.772 \times 10^{-7}$**.

### Independent Zero-Float Verification (~17 seconds)
```bash
cd c1b_150528
sha256sum -c SHA256SUMS
python3 -O -I verify.py construction.json --negative-controls
```

---

## Archived Earlier Certificates
- `c1b_lower_n400_deep/`: Earlier pure-$h$ $n = 400$ 1D Bessel + 1,666 Triangle-cut LB (`0.380628374981*`, `v2.4.0`).
- `c1b_lower_n380_idea4/`: Archived $n = 380$ 21-leaf $c_1$ experiment (`v2.5.0`; superseded by `c1b_lower_n400_k5/`, see erratum note above).
- `c1b_lower_n400_tri/`, `c1b_lower_n340_tri/`, `c1b_lower_n400/`, `c1b_lower_n280/`: Earlier LB milestones.
- `c1b_75264/` (`0.3808556354299993*`), `c1b_37632/` (`0.3808556354300093*`): Earlier UB milestones.
