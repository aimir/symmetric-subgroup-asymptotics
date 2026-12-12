#!/usr/bin/env python3
"""Independently check the affine local actions below degree 256, using exact integer arithmetic only."""
import argparse
import json
from math import isqrt, prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(n):
    return type(n) is int and n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def scope():
    # Enumerate degrees, unlike the producer's enumeration of (p,d).
    result = []
    for u in range(2, 256):
        if u in {2, 3, 4, 5, 8, 9, 16}:
            continue
        p = next(q for q in range(2, u + 1) if u % q == 0)
        v, d = u, 0
        while v % p == 0:
            v //= p
            d += 1
        if v == 1:
            result.append((u, p, d))
    return result


def verify(data):
    require(data['schema'] == 1 and data['upper_exclusive'] == 256, 'schema')
    require(data['excluded_degrees'] == [2, 3, 4, 5, 8, 9, 16], 'excluded degrees')
    rows = data['rows']
    require([(r['u'], r['p'], r['d']) for r in rows] == scope(), 'coverage')
    for row in rows:
        u, p, d = row['u'], row['p'], row['d']
        factors = {int(q): e for q, e in row['affine_factors'].items()}
        require(len(factors) == len(row['affine_factors']), 'duplicate factor')
        require(all(prime(q) and type(e) is int and e > 0
                    for q, e in factors.items()), 'prime factorization')
        # Count ordered bases, independently of the producer's product formula.
        require(prod(q ** e for q, e in factors.items()) ==
                u * prod(u - p ** j for j in range(d)), 'affine order')
        c = sum(factors.values())
        require(row['c'] == c, 'composition-factor bound')
        require(row['slack'] == 25575 * u - 54272 * c - 38400, 'slack')
    require(len(rows) == 62, 'row count')
    require([r['u'] for r in rows if r['slack'] < 0] == [7, 32], 'exception list')
    require(min((r['slack'], r['u']) for r in rows if r['slack'] >= 0) ==
            (861, 27), 'least positive slack')
    # The group-theoretic bound c<=7 at degree 32 is supplied by the small affine primitive check.
    require(data['repaired_degree32'] ==
            dict(u=32, c=7, slack=25575 * 32 - 54272 * 7 - 38400), 'degree 32')
    require(data['repaired_degree32']['slack'] >= 0, 'degree-32 inequality')
    require(data['tail_base'] ==
            dict(b=9, u=256, c=90, slack=25575 * 256 - 54272 * 90 - 38400),
            'tail base')
    require(data['tail_base']['slack'] == 1624320, 'tail-base inequality')
    return len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    args = parser.parse_args()
    count = verify(json.loads(args.certificate.read_text()))
    print(f'VERIFIED: {count} rows, 60 passing, exceptions [7, 32]; '
          'degree-32 arithmetic and dyadic base checked')


if __name__ == '__main__':
    main()
