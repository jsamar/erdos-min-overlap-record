# Certified Pure-$h$ $n = 500$ Lower Bound for Erdős Minimum Overlap Constant ($C_{1b} \ge 0.3806350250521232^*$)

- **Strict 16-decimal floor:** `0.3806350250521232`
- **Strict 35-decimal floor:** `0.38063502505212322447470830770649724`
- **Formulation:** 100% Pure-$h$ (`c1`-free, `alpha_c1 = beta_c1 = 0`), 17-leaf 1D Bessel random-offset SDP partition on $h(f) \in [0, 1]$ (`[-1, 0)` covered by reflection $f(x) \mapsto f(2-x)$, zero symmetry assumed on $f$).
- **Credits & License:** Extends the 17-leaf 1D random-offset Bessel pure-$h$ framework and Leaves `2..16` under `CC-BY-4.0` from Sonny (`[Son2026]` Zenodo `10.5281/zenodo.24592093`, `[Son2026b]` Zenodo `10.5281/zenodo.24658044`).
- **Bottleneck Leaf (Leaf 0, $n = 500$, $h \in [0, 0.0015]$) Cut Breakdown (18,710 total cuts across 9 sound families):**
  - `5,168` interior 3-point metric triangle cuts (`tri_cuts`)
  - `8,882` wrapped-boundary $(z_0 \pm z_n)$ 3-point triangle cuts (`wb_tri_cuts`)
  - `143` boundary RLT cuts (`boundary_rlt_cuts`)
  - `956` interior 5-point $K_5$ hypermetric cuts (`k5_cuts`)
  - `1,585` wrapped-boundary $K_5$ cuts (`wb_k5_cuts`)
  - `308` **$\delta$-coupled boundary RLT cuts** (`delta_bnd_cuts`, exploiting $(\tfrac{1}{2} \mp \delta + s_a z_{0,n})(1 + s_b z_i) \ge 0$ and $(\tfrac{1}{2}-\delta+s_a z_0)(\tfrac{1}{2}+\delta+s_b z_n) \ge 0$ with $\mathbb{E}[\tfrac{1}{4}-\delta^2] = \tfrac{1}{6}$)
  - `538` **7-point $K_7$ heptagonal cut-polytope facets** (`k7_cuts`)
  - `746` **wrapped-boundary $K_7$ facets** (`wb_k7_cuts`)
  - `384` **9-point $K_9$ nonagonal cut-polytope facets** (`k9_cuts`)
- **Certificate SHA-256 (`cert_global_pure_h_v3.json`):** `5e214152f7d97f1dd48aca96a68e698776ed63075869c243a573dd945d105cfb`

## Standalone Zero-Float Verification (~6 s, Python 3 stdlib only, 0 AST asserts)

```bash
python3 -O -I verify_lower.py cert_global_pure_h_v3.json --negative-controls
```

Proves strict positive definiteness of all 17 exact-integer moment matrices via `exact_int_cholesky_gershgorin` (`Leaf 0 rel_margin >= 0.9999742`, all 17 leaves `>= 0.9952973`), verifies exact rational coverage of $[0, 1]$ with zero gaps, and passes **16/16 adversarial negative control groups (`NC1–NC16`)**.
