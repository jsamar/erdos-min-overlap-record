#!/usr/bin/env python3
"""
Standalone zero-float exact integer verifier for Erdős Problem #36 (C_1b) step-function witness.
Verifies:
  1. Exact box constraints: 0 <= q_i <= D for all i = 0..N-1.
  2. Exact mass constraint: sum(q_i) == (N * D) // 2  (i.e., integral_0^2 h(x) dx == 1).
  3. Exact all-shift overlap T_m = sum_i q_i * (D - q_{i - (m - (N - 1))}) via byte-aligned
     Kronecker integer multiplication (exact arbitrary-precision Python int).
  4. Independent O(N) direct integer summation at the argmax shift m*.
  5. Exact rational comparison against PR #419 (willk30) and [A2026].
  6. Optional --negative-controls self-test proving corrupted witnesses are rejected.
"""
import argparse
import hashlib
import json
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction

PR419_EXACT = Fraction(270730612195671389820648367, 710848381933401954727231488)
PR414_EXACT = Fraction(2462273619527794579322422405079, 6465103708838880000000000000000)


def verify_witness(q_list, D: int, expected_num: int = None, expected_den: int = None):
    N = len(q_list)
    if N <= 0 or (N % 2) != 0:
        raise ValueError(f"N must be positive even integer, got {N}")
    if D <= 0:
        raise ValueError(f"D must be positive integer, got {D}")
    if min(q_list) < 0 or max(q_list) > D:
        raise ValueError(f"Box constraint violated: min={min(q_list)}, max={max(q_list)}, D={D}")
    target_sum = (N // 2) * D
    actual_sum = sum(q_list)
    if actual_sum != target_sum:
        raise ValueError(f"Mass constraint violated: sum={actual_sum} != {target_sum}")

    # Exact byte-aligned Kronecker multiplication for T_m = (q * (D - q)[::-1])[m]
    g_rev = [D - x for x in reversed(q_list)]
    max_entry = N * D * D
    nbytes = (max_entry.bit_length() + 8) // 8
    A = int.from_bytes(b"".join(x.to_bytes(nbytes, "little") for x in q_list), "little")
    B = int.from_bytes(b"".join(x.to_bytes(nbytes, "little") for x in g_rev), "little")
    P = A * B
    P_bytes = P.to_bytes((2 * N - 1) * nbytes + nbytes, "little")
    T = [int.from_bytes(P_bytes[k * nbytes : (k + 1) * nbytes], "little") for k in range(2 * N - 1)]

    max_T = max(T)
    argmax_k = T.index(max_T)
    off = argmax_k - (N - 1)

    # Independent O(N) direct integer sum at argmax shift
    direct_T = 0
    for i in range(N):
        j = i - off
        if 0 <= j < N:
            direct_T += q_list[i] * (D - q_list[j])
    if direct_T != max_T:
        raise RuntimeError(f"Kronecker vs direct O(N) mismatch: {max_T} != {direct_T}")

    # Also verify exact conservation identity: sum(T) == (sum q) * (sum (D - q)) == ((N/2)*D)^2
    if sum(T) != target_sum * target_sum:
        raise RuntimeError(f"Conservation identity failed: sum(T)={sum(T)} != {target_sum**2}")

    exact = Fraction(max_T, (N * D * D) // 2)
    if expected_num is not None and expected_den is not None:
        if exact != Fraction(expected_num, expected_den):
            raise RuntimeError(f"Exact bound {exact} != expected {expected_num}/{expected_den}")
    return exact, argmax_k, off


def run_negative_controls(q_list, D: int):
    # 1. Mass violation must raise
    bad_mass = list(q_list)
    idx = next(i for i, v in enumerate(bad_mass) if v < D)
    bad_mass[idx] += 1
    try:
        verify_witness(bad_mass, D)
        raise AssertionError("Negative control 1 (mass) failed to reject!")
    except ValueError:
        pass

    # 2. Box violation must raise
    bad_box = list(q_list)
    bad_box[0] = -1
    try:
        verify_witness(bad_box, D)
        raise AssertionError("Negative control 2 (box) failed to reject!")
    except ValueError:
        pass

    # 3. Expected-bound mismatch must raise
    try:
        verify_witness(q_list, D, expected_num=1, expected_den=3)
        raise AssertionError("Negative control 3 (wrong bound) failed to reject!")
    except RuntimeError:
        pass
    print("Negative controls: ALL 3 PASSED (rejected mass, box, and wrong-bound tampering).")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("json_path", nargs="?", default="construction.json")
    ap.add_argument("--negative-controls", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    with open(args.json_path, "rb") as f:
        raw_bytes = f.read()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    data = json.loads(raw_bytes.decode("utf-8"))

    q_list = [int(v) for v in data["values"]]
    D = int(data["denominator"])
    exp_num = int(data["exact_upper_bound"]["numerator"])
    exp_den = int(data["exact_upper_bound"]["denominator"])

    exact, argmax_k, off = verify_witness(q_list, D, exp_num, exp_den)
    getcontext().prec = 50
    dec = Decimal(exact.numerator) / Decimal(exact.denominator)
    diff_419 = exact - PR419_EXACT
    diff_414 = exact - PR414_EXACT

    print(f"File          : {args.json_path}")
    print(f"SHA-256       : {sha}")
    print(f"N, D          : N={len(q_list)}, D={D}")
    print(f"Exact mass    : 1 (PASS)")
    print(f"Box [0, 1]    : PASS")
    print(f"Conservation  : sum(T) == (N*D/2)^2 (PASS)")
    print(f"Direct O(N)   : PASS at k={argmax_k}, s={off}/{len(q_list)//2}")
    print(f"Exact bound   : {exact.numerator} / {exact.denominator}")
    print(f"Decimal (35d) : {str(dec)[:37]}")
    print(f"vs PR #419    : {float(diff_419):+.6e} (strictly better: {exact < PR419_EXACT})")
    print(f"vs PR #414    : {float(diff_414):+.6e} (strictly better: {exact < PR414_EXACT})")
    print(f"Elapsed       : {time.time() - t0:.2f}s")

    if args.negative_controls:
        run_negative_controls(q_list, D)


if __name__ == "__main__":
    main()
