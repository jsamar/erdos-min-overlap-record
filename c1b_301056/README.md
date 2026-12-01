# Erdős Problem #36 (`C_1b`) Upper Bound Witness — `N = 301,056` (`[Sam2026f]`)

Zero-float certified step-function upper bound for the Erdős Minimum Overlap Constant $C_{1b}$:

- **Exact fraction:** `45863549657311634054951521347561961 / 120422400000000000000000000000000000`
- **Decimal (35d):** `0.38085563530797952918187580838417072`
- **16-decimal outward ceiling:** `0.3808556353079796`
- **Grid & denominator:** $N = 301{,}056$ equal cells on $[0, 2]$, common denominator $D = 10^{16}$, $0 \le q_i \le D$, exact mass $\sum_{i=0}^{N-1} q_i = \frac{N}{2} D$
- **Argmax shift:** $k = 356{,}127$, offset $+55{,}072$ ($s = 1721/4704$)
- **SHA-256 (`construction.json`):** `5e14d4c358d8890c4eabf60c2979cc044ee31494ddd2f02e32cb87992f65dfbd`
- **Method:** Resolution push ($N = 150{,}528 \to 301{,}056$) on top of `[Sam2026c]`, refined via staggered block-mean-fixed Barzilai–Borwein updates ($B \in \{32, 16, 8, 4, 2\}$ + global) with 31-digit Double-Double polishing (motivated by the even-shift sub-cell conditioning diagnosis of `[Son2026c]`).

## Independent Zero-Float Verification

Requires **only Python 3 standard library** (zero external packages, zero floating-point arithmetic, ~23–28 s on CPU):

```bash
python3 -O -I verify.py construction.json --negative-controls
```
