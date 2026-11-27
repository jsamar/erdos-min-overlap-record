#!/usr/bin/env python3
"""
Standalone, zero-dependency exact rational verifier for Erdos Problem #36 (Minimum Overlap Constant C_1b).
Author: J. P. Samar (2026).

Given a step function h on [0, 2] with N equal intervals and exact rational heights h_i = p_i / D in [0, 1]
such that (2/N) * sum(h_i) = 1 (i.e., sum(p_i) = (N/2) * D), computes the EXACT supremum:
    mu(h) = max_{k in [-(N-1), N-1]} (2/N) * sum_{0 <= i < N, 0 <= i+k < N} h_i * (1 - h_{i+k})
in 100% exact arbitrary-precision integer arithmetic using Kronecker substitution (big-integer multiplication),
with zero floating-point rounding error.
"""
import hashlib
import json
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from math import gcd


def exact_convolve_ints(a: list[int], b: list[int]) -> list[int]:
    """Exact integer linear convolution of non-negative lists a, b via byte-aligned Kronecker substitution."""
    max_a = max(a) if a else 0
    max_b = max(b) if b else 0
    n = len(a)
    max_coeff = n * max_a * max_b
    nbytes = (max_coeff.bit_length() + 8) // 8  # byte-aligned width so pack/unpack are O(N)

    # Pack lists into single big integers (little-endian base 256^nbytes)
    int_a = int.from_bytes(b"".join(x.to_bytes(nbytes, "little") for x in a), "little")
    int_b = int.from_bytes(b"".join(x.to_bytes(nbytes, "little") for x in b), "little")

    prod = int_a * int_b
    out_len = len(a) + len(b) - 1
    raw = prod.to_bytes(out_len * nbytes, "little")
    return [int.from_bytes(raw[i * nbytes : (i + 1) * nbytes], "little") for i in range(out_len)]


def verify_file(path: str) -> dict:
    raw = open(path, "rb").read()
    sha256 = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw)
    vals_str = data["values"]
    n = len(vals_str)
    assert n > 0 and n % 2 == 0, "Length N must be a positive even integer"

    fracs = [Fraction(s) for s in vals_str]
    denom = 1
    for f in fracs:
        assert Fraction(0) <= f <= Fraction(1), f"Height out of [0,1]: {f}"
        denom = (denom * f.denominator) // gcd(denom, f.denominator)

    p = [int(f.numerator * (denom // f.denominator)) for f in fracs]
    q = [denom - x for x in p]

    # Check exact mass == 1: (2/N) * sum(p_i / D) == 1  <=>  2 * sum(p) == N * D
    sum_p = sum(p)
    assert 2 * sum_p == n * denom, f"Mass != 1: 2*sum(p)={2*sum_p} vs N*D={n*denom}"

    # Exact cross-correlation sum_{i} p[i] * q[i + k] for all k = -(N-1)..+(N-1)
    # Using linear convolution of p with reversed q:
    # conv[m] = sum_{i} p[i] * q_rev[m - i] = sum_{i} p[i] * q[N - 1 - m + i]
    # Setting k = N - 1 - m covers all k in [-(N-1), N-1]!
    sys.set_int_max_str_digits(0)
    conv = exact_convolve_ints(p, q[::-1])
    best_num = max(conv)
    best_m = conv.index(best_num)
    peak_shift = (n - 1) - best_m

    # Exact score = (2 / (N * D^2)) * best_num = best_num / ((N // 2) * D^2)
    score_frac = Fraction(best_num, (n // 2) * denom * denom)

    getcontext().prec = 40
    dec_val = Decimal(score_frac.numerator) / Decimal(score_frac.denominator)

    return {
        "valid": True,
        "sha256": sha256,
        "length": n,
        "denominator": denom,
        "mass_exact": "1",
        "peak_shift_in_bins": peak_shift,
        "score_exact": f"{score_frac.numerator}/{score_frac.denominator}",
        "score_decimal_30": f"{dec_val:.30f}",
    }


if __name__ == "__main__":
    target = sys.argv[1] if len(sys.argv) > 1 else "construction.json"
    res = verify_file(target)
    print(json.dumps(res, indent=2))
