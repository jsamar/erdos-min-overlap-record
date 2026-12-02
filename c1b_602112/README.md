# Erdős Problem #36 (`C_1b`) Upper Bound Witness — `N = 602,112` (`[Sam2026f]`)

Zero-float certified step-function upper bound for the Erdős Minimum Overlap Constant $C_{1b}$:

- **Exact fraction:** `3821962471432548215257202714868601559 / 10035200000000000000000000000000000000`
- **Decimal (35d):** `0.38085563530697427208797061492233354`
- **16-decimal outward ceiling:** `0.3808556353069743`
- **Grid & denominator:** $N = 602{,}112$ equal cells on $[0, 2)$, common denominator $D = 10^{16}$, $0 \le q_i \le D$, exact mass $\sum_{i=0}^{N-1} q_i = \frac{N}{2} D$
- **Argmax shift:** $k = 538{,}751$, offset $-63{,}360$ ($s = -165/784$)
- **SHA-256 (`construction.json`):** `8ef4e2b9ce25bf4998d633a0ed1889eb85d9f960a4bee9252c817ab8b73f056f`
- **Method:** Resolution push ($N = 150{,}528 \to 301{,}056 \to 602{,}112$) on the `[Sam2026c]` lineage, refined via staggered block-mean-fixed Barzilai–Borwein updates ($B \in \{32, 16, 8, 4, 2\}$ + global) with 31-digit Double-Double polishing (motivated by the even-shift sub-cell conditioning diagnosis of `[Son2026c]`).

## Independent Zero-Float Verification

Requires **only Python 3 standard library** (zero external packages, zero floating-point arithmetic, ~97 s on CPU):

```bash
python3 -O -I verify.py construction.json --negative-controls
```
