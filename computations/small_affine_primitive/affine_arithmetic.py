#!/usr/bin/env python3
"""Produce the exact forty-row arithmetic certificate for the small affine primitive actions."""
import argparse
from fractions import Fraction
import json
from pathlib import Path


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


def certificate():
    logs = {}

    def weight(p):
        if p == 2:
            return Fraction(1, 4)
        if p == 3:
            return Fraction(3, 8)
        # For odd p, p**1000 is not a power of two. No floating point is used.
        m = (p ** 1000).bit_length()
        logs[str(p)] = m
        return Fraction(m, 1000 * p)

    rows = []
    for p in range(2, 128):
        if factor(p) != {p: 1}:
            continue
        d, k = 1, p
        while k < 128:
            if k >= 5:
                factors = {p: d * (d - 1) // 2}
                for j in range(1, d + 1):
                    for q, e in factor(p ** j - 1).items():
                        factors[q] = factors.get(q, 0) + e
                factors = {q: e for q, e in factors.items() if e}
                charge = weight(p) + sum(e * weight(q) for q, e in factors.items())
                margin = Fraction(k - k % 2, 8) - charge
                rows.append(dict(k=k, p=p, d=d, gl_factors=factors,
                                 charge=[charge.numerator, charge.denominator],
                                 margin=[margin.numerator, margin.denominator]))
            d, k = d + 1, k * p
    rows.sort(key=lambda row: row['k'])
    return dict(schema=1, log_denominator=1000, log_numerators=logs, rows=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True,
                        help='Certificate path; keep generated output outside the repository.')
    args = parser.parse_args()
    data = certificate()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(data, indent=2) + '\n')
    failures = [r['k'] for r in data['rows'] if Fraction(*r['margin']) <= 0]
    print(f"Wrote {len(data['rows'])} rows; coarse exceptions: {failures}")


if __name__ == '__main__':
    main()
