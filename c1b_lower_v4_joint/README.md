# Certified Continuum Lower Bound for Erdős Minimum Overlap Constant: $C_{1b} \ge 0.3806358249108542$

**Strict 25-decimal exact-rational floor:** `0.3806358249108542485996804`

## Method (Pure-$h$ Joint Diagonal-Slack + Bernoulli Subadditivity SDP v4)
- **18-leaf exact partition of $h(f) \in [0, 1]$** (covering $[-1, 0)$ by $f(x) \mapsto f(2-x)$; zero symmetry assumed on $f$):
  - **Leaf 0 (`[0, 0.00075]`, $n = 320$, sole bottleneck):** Jointly optimizes the random-offset 1D Bessel SDP with all 9 sound cut families (`tri`, `wb_tri`, `boundary_rlt`, `k5`, `wb_k5`, `delta_bnd`, `k7`, `wb_k7`, `k9`) **simultaneously** with the exact lag-0 diagonal-slack identity $\sum_{i=0}^n \mathbb{E}(c_i^2 - Z_i^2) = 2n S_0$, Bernoulli subadditivity $S_j + S_{-j} \le 6j S_0$ ($j \ge 1$), exact moment-variance gain $G = \frac{2}{5n^2}\frac{q_0}{2+q_0}\frac{4}{3n}$, and exact binary-dyadic PD-margin trim ($\eta = 1817004288/2^{63}$). Certifies **`0.3806358249108542485996804`**.
  - **Leaf 1 (`[0.00075, 0.0015]`, $n = 500$):** Certifies `0.3806407678176957`.
  - **Leaf 2 (`[0.0015, 0.003]`, $n = 400$):** Certifies `0.3806552419322702` (from `v2.7.0`).
  - **Leaves 3–17 (`[0.003, 1.0]`):** Reused under `CC-BY-4.0` from Sonny (`[Son2026]`, `>= 0.38068652`).

## Zero-Float Offline Replay (Pure Python 3 Stdlib, ~8.4 s)
```bash
python3 -I -O -B verify_lower_pure_h_v4.py cert_global_pure_h_v4.json --negative-controls
```
- **Certificate SHA-256:** `d6f3e3494195397869de7958c2f08d9214bb2074d1e03859d87267b48b0ac04a`
- **Attribution:** Extends `[Sam2026e]` (`v2.7.0`, `0.380635025052`) and Leaves `3..17` under `CC-BY-4.0` from Sonny (`[Son2026]`). Diagonal-slack / Bernoulli subadditivity refinement inspired by `flash631` (`Okidoki9903/unsolved-science #3750`), jointly embedded into the conic SDP here for a $+7.999 \times 10^{-7}$ gain over `v2.7.0` ($+4.788 \times 10^{-7}$ over `#3750`).
