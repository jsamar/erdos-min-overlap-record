# Erdős Minimum Overlap Constant ($C_{1b}$) — Verified Upper Bound Construction

**Author:** J. P. Samar (2026)  
**Upper Bound:** $C_{1b} \le 0.380858550305703855603756527771\ldots$  
**Exact Fraction:** `21839952708730281895741814328464407 / 57344000000000000000000000000000000`  
**Steps ($N$):** `114,688` ($7 \times 2^{14}$) equal intervals on $[0, 2]$  
**Construction SHA-256:** `065f868d2cb6a725c586be952fceb933ff1b58277b5a3c5bfff4f91ff654f16a`

## Summary

This repository contains an explicit, exact-rational 114,688-piece step function $h : [0, 2] \to [0, 1]$ with $\int_0^2 h(x)\,dx = 1$ establishing a tighter certified upper bound on Erdős's minimum overlap constant (Erdős Problem #36 / constant $C_{1b}$ in Terence Tao's [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems) catalogue):

$$
\sup_{t \in [-2, 2]} \int_{[0, 2] \cap [-t, 2-t]} h(x)\bigl(1 - h(x+t)\bigr)\,dx
= \frac{21839952708730281895741814328464407}{57344000000000000000000000000000000}
\approx 0.38085855030570385560\ldots
$$

This improves upon the previous record of $0.38085855031642856010\ldots$ by Atris Labs [A2026] (which itself refined the 3,584-step CodexProLong construction [EA2026]) by $-1.0725 \times 10^{-11}$.

## Method

Refined from the public 114,688-step Atris Labs construction [A2026] using an exact subspace cutting-plane sequential linear programming (SLP) solver (`HiGHS` dual simplex) over sliding fine windows, random global free subsets, and mirror-symmetric cell pairs with exact all-shift $O(N \log N)$ FFT quadratic ray-search, followed by exact mass-preserving rationalization over common denominator $D = 10^{15}$.

## Independent Verification

Run the standalone, zero-dependency pure-Python exact-integer verifier (uses Kronecker substitution for exact arbitrary-precision integer convolution — zero floating-point arithmetic):

```bash
python3 verify.py construction.json
```

It independently verifies:
- `length == 114688`
- `0 <= h_i <= 1` for every interval
- Exact total mass $\int_0^2 h(x)\,dx = 1$
- Exact rational maximum over all $2N - 1 = 229{,}375$ positive and negative grid shifts (with zero extension outside $[0, 2]$).

## Attribution & References

- **[A2026]** Atris Labs, *Record constructions for open math constants, with exact scorers*, 2026 (`atrislabs/records`, commit `1fa857a021dd`).
- **[EA2026]** CodexProLong, EinsteinArena leaderboard for Erdős minimum overlap problem, 2026.
- **[H2016]** J. K. Haugland, *The minimum overlap problem revisited*, arXiv:1609.08000, 2016.
