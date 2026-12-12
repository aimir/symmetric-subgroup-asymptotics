#!/usr/bin/env python3
"""Produce the exact 62-row arithmetic certificate for the affine local actions below degree 256."""
import argparse
import json
from pathlib import Path


EXCLUDED = {2, 3, 4, 5, 8, 9, 16}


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
    rows = []
    for p in range(2, 256):
        if factor(p) != {p: 1}:
            continue
        d, u = 1, p
        while u < 256:
            if u not in EXCLUDED:
                # |AGL_d(p)| = p^(d(d+1)/2) prod_{j=1}^d (p^j-1).
                factors = {p: d * (d + 1) // 2}
                for j in range(1, d + 1):
                    for q, e in factor(p ** j - 1).items():
                        factors[q] = factors.get(q, 0) + e
                c = sum(factors.values())
                rows.append(dict(u=u, p=p, d=d, affine_factors=factors,
                                 c=c, slack=25575 * u - 54272 * c - 38400))
            d, u = d + 1, u * p
    rows.sort(key=lambda row: row['u'])
    return dict(schema=1, upper_exclusive=256, excluded_degrees=sorted(EXCLUDED),
                rows=rows,
                repaired_degree32=dict(u=32, c=7,
                                       slack=25575 * 32 - 54272 * 7 - 38400),
                tail_base=dict(b=9, u=256, c=90,
                               slack=25575 * 256 - 54272 * 90 - 38400))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True,
                        help='Certificate path; keep generated output outside the repository.')
    args = parser.parse_args()
    data = certificate()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(data, indent=2) + '\n')
    failures = [r['u'] for r in data['rows'] if r['slack'] < 0]
    least = min((r['slack'], r['u']) for r in data['rows'] if r['slack'] >= 0)
    print(f"Wrote {len(data['rows'])} rows; coarse exceptions: {failures}; "
          f"least passing slack {least[0]} at degree {least[1]}")


if __name__ == '__main__':
    main()
