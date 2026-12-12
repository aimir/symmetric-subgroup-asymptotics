#!/usr/bin/env python3
"""Produce the exact arithmetic certificate for the small affine blocks.

The local profiles and induced-module inequalities are proved in the paper.
This producer uses no GAP data and writes only the explicitly requested file.
Run verify_block_margins.py separately to replay the certificate.
"""

import argparse
import json
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path


PROFILES = {
    "C2": (2, [(2, 1)]),
    "C3": (3, [(3, 1)]),
    "S3": (3, [(2, 1), (3, 1)]),
    "A4": (4, [(2, 2), (3, 1)]),
    "S4": (4, [(2, 2), (3, 1), (2, 1)]),
    "u5": (5, [(2, 2), (5, 1)]),
    "u8": (8, [(2, 3), (3, 1), (7, 1)]),
    "u9": (9, [(2, 4), (3, 2), (3, 1)]),
    "u16": (16, [(2, 4)]),
}
WEIGHTS = {2: Q(1, 2), 3: Q(17, 32), 5: Q(7, 15), 7: Q(3, 7)}
TYPICAL_WEIGHTS = {**WEIGHTS, 2: Q(1, 4), 3: Q(3, 8)}
TAIL_BOUNDS = {
    2048: {2: Q(127, 512), 3: Q(1, 2048), 5: Q(1, 2048), 7: Q(1, 2048)},
    27: {2: Q(1, 27), 3: Q(1, 3), 5: Q(1, 27), 7: Q(1, 27)},
    25: {2: Q(1, 25), 3: Q(1, 25), 5: Q(7, 24), 7: Q(1, 25)},
    7: {2: Q(1, 7), 3: Q(1, 7), 5: Q(1, 7), 7: Q(1, 3)},
    11: {p: Q(1, 11) for p in (2, 3, 5, 7)},
}


def factor(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def module_bound(ell, p, a):
    """Minimum of applicable uncapped integer bounds, with exact square root."""
    factors = factor(ell)
    e = factors.get(p, 0)
    bounds = [a * ell // 2]
    prime_powers = [q**f for q, f in factors.items() if q != p]
    if prime_powers:
        bounds.append(a * ell // max(prime_powers))
    if e:
        bounds.append(isqrt(2 * a * a * ell * ell // (3 * (p - 1) * e)))
    if len(factors) == 1:
        theta = sum((q - 1) * f for q, f in factors.items())
        bounds.extend((a * ell * comb(theta, theta // 2) // 2**theta, a * p**e))
    return min(bounds)


def certificate():
    ells = sorted({2**a * 3**b * 5**c
                   for a in range(11) for b in range(3) for c in range(2)} - {1})
    tail = []
    finite = []
    for name, (u, layers) in PROFILES.items():
        ratio = 8 if u == 16 else 1
        for d, bounds in TAIL_BOUNDS.items():
            reserve = Q(1, 8 * d) if u % 2 else Q(0)
            margin = Q(u - ratio, 8) - reserve - sum(
                a * WEIGHTS[p] * bounds[p] for p, a in layers)
            tail.append({"name": name, "divisor": d, "margin": str(margin),
                         "threshold": str(Q(u, 4096))})
        for ell in ells:
            if (name, ell) == ("C2", 2):
                continue
            available = Q(u * ell - (u * ell) % 2 - ratio * ell, 8)
            bounds = [{"p": p, "a": a, "H": module_bound(ell, p, a)}
                      for p, a in layers]
            ordinary = available - sum(x["H"] * WEIGHTS[x["p"]] for x in bounds)
            typical = available - sum(x["H"] * TYPICAL_WEIGHTS[x["p"]] for x in bounds)
            kind = ("ordinary" if ordinary >= Q(u * ell, 4096)
                    else "typical" if typical > 0 else "degree24_blocks")
            finite.append({"name": name, "u": u, "ell": ell,
                           "ordinary": str(ordinary), "typical": str(typical),
                           "kind": kind, "layers": bounds})
    return {"format_version": 1, "finite": finite, "tail": tail,
            "profiles": PROFILES,
            "tail_bounds": {d: {p: str(b) for p, b in bounds.items()}
                            for d, bounds in TAIL_BOUNDS.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path,
                        help="explicit destination for the JSON certificate")
    args = parser.parse_args()
    result = certificate()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"WROTE {len(result['finite'])} finite and {len(result['tail'])} tail cases "
          f"to {args.output}; run the independent verifier before use.")


if __name__ == "__main__":
    main()
