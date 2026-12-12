#!/usr/bin/env python3
"""Independently verify the arithmetic certificate for the small affine blocks, using integers only.

This program does not import the producer. The paper supplies the local
profiles and induced-module bounds; this consumer checks their finite uses.
The square-root bound is checked by squaring, without an integer square root.
"""

import argparse
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path


EXPECTED = {
    "C2": (2, [(2, 1)]), "C3": (3, [(3, 1)]),
    "S3": (3, [(2, 1), (3, 1)]), "A4": (4, [(2, 2), (3, 1)]),
    "S4": (4, [(2, 2), (3, 1), (2, 1)]),
    "u5": (5, [(2, 2), (5, 1)]),
    "u8": (8, [(2, 3), (3, 1), (7, 1)]),
    "u9": (9, [(2, 4), (3, 2), (3, 1)]), "u16": (16, [(2, 4)]),
}
WEIGHTS = {2: Q(1, 2), 3: Q(17, 32), 5: Q(7, 15), 7: Q(3, 7)}
TYPICAL = {**WEIGHTS, 2: Q(1, 4), 3: Q(3, 8)}
RESIDUAL = {("C2", 4), ("S3", 2), ("S3", 3), ("S3", 6), ("A4", 2),
            ("S4", 2), ("S4", 3), ("S4", 4), ("S4", 6), ("u9", 2)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def factors(n):
    result = []
    for p in range(2, n + 1):
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            result.append((p, e))
        if n == 1:
            break
    return result


def valid_h(h, ell, p, a):
    if type(h) is not int or h < 0:
        return False
    fs = factors(ell)
    e = dict(fs).get(p, 0)
    checks = [h >= a * ell // 2]
    checks.extend(h >= a * ell // q**f for q, f in fs if q != p)
    if e:
        # h >= floor(sqrt(y)) exactly when (h+1)^2 > y.
        checks.append(Q((h + 1)**2) > Q(2 * a * a * ell * ell, 3 * (p - 1) * e))
    if len(fs) == 1:
        q, f = fs[0]
        theta = (q - 1) * f
        checks.extend((h >= a * ell * comb(theta, theta // 2) // 2**theta,
                       h >= a * p**e))
    return any(checks)


def verify(data):
    require(data["format_version"] == 1, "unsupported certificate version")
    require(3**32 < 2**51 and 5**3 < 2**7 and 7 < 2**3,
            "rational logarithm bounds")
    require(set(data["profiles"]) == set(EXPECTED), "profile coverage")
    for name, (u, pairs) in EXPECTED.items():
        require(data["profiles"][name] == [u, [list(x) for x in pairs]],
                f"profile mismatch: {name}")
    ells = {d for d in range(2, 46081) if 46080 % d == 0}
    require(len(ells) == 65, "divisor scope")
    seen, failures = set(), set()
    counts = {"ordinary": 0, "typical": 0, "degree24_blocks": 0}
    typical_ells = []
    for row in data["finite"]:
        name, ell = row["name"], row["ell"]
        u, pairs = EXPECTED[name]
        require(row["u"] == u and ell in ells and (name, ell) != ("C2", 2),
                "invalid finite scope")
        require((name, ell) not in seen, "duplicate finite row")
        seen.add((name, ell))
        require([(x["p"], x["a"]) for x in row["layers"]] == pairs,
                "layer mismatch")
        for x in row["layers"]:
            require(valid_h(x["H"], ell, x["p"], x["a"]), "invalid module bound")
        v = (8 if name == "u16" else 1) * ell
        available = Q(u * ell - (u * ell) % 2 - v, 8)
        ordinary = available - sum(x["H"] * WEIGHTS[x["p"]] for x in row["layers"])
        typical = available - sum(x["H"] * TYPICAL[x["p"]] for x in row["layers"])
        require(ordinary == Q(row["ordinary"]) and typical == Q(row["typical"]),
                "incorrect recorded margin")
        kind = row["kind"]
        expected_kind = ("ordinary" if ordinary >= Q(u * ell, 4096)
                         else "typical" if typical > 0 else "degree24_blocks")
        require(kind == expected_kind, "incorrect row classification")
        counts[kind] += 1
        if kind == "typical":
            typical_ells.append(ell)
        elif kind == "degree24_blocks":
            failures.add((name, ell))
    require(seen == {(name, ell) for name in EXPECTED for ell in ells} - {("C2", 2)},
            "incomplete finite scope")
    require(failures == RESIDUAL, "incorrect residual list")
    require(counts == {"ordinary": 511, "typical": 63, "degree24_blocks": 10}, "case counts")
    require(max(typical_ells) == 3072, "typical block-count bound")

    divisors = (2048, 27, 25, 7, 11)
    require(set(data["tail_bounds"]) == {str(d) for d in divisors}, "tail-bound scope")
    seen_tail = set()
    for row in data["tail"]:
        name, d = row["name"], row["divisor"]
        require(d in divisors, "unknown tail divisor")
        u, pairs = EXPECTED[name]
        bs = {int(p): Q(b) for p, b in data["tail_bounds"][str(d)].items()}
        require(set(bs) == set(WEIGHTS), "tail characteristics")
        for p, b in bs.items():
            require(b >= 0, "negative tail bound")
            if d == 11:
                require(b >= Q(1, 11), "large-prime tail bound")
            else:
                q, e = factors(d)[0]
                require(b * b >= Q(2, 3 * (p - 1) * e) if p == q
                        else b >= Q(1, d), "invalid tail bound")
        margin = (Q(u - (8 if name == "u16" else 1), 8)
                  - (Q(1, 8 * d) if u % 2 else Q(0))
                  - sum(a * WEIGHTS[p] * bs[p] for p, a in pairs))
        require(margin == Q(row["margin"]) and Q(row["threshold"]) == Q(u, 4096),
                "incorrect tail margin")
        require(margin > Q(u, 4096), "nonpositive tail reserve")
        require((name, d) not in seen_tail, "duplicate tail row")
        seen_tail.add((name, d))
    require(seen_tail == {(name, d) for name in EXPECTED for d in divisors},
            "incomplete tail scope")
    require(Q(3, 4) + Q(9, 8) < 2 and Q(4, 4) + Q(6, 8) < 2,
            "proper degree-nine stabilizer inequalities")
    return len(seen), counts, len(seen_tail)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        finite, counts, tail = verify(json.loads(args.certificate.read_text()))
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as exc:
        parser.exit(1, f"FAIL: {exc}\n")
    print(f"VERIFIED {finite} finite cases {counts} and {tail} tail cases; "
          "no provisional input read.")


if __name__ == "__main__":
    main()
