#!/usr/bin/env python3
"""Independently check the forty-row arithmetic for the small affine primitive actions, using only integer arithmetic and fractions."""
import argparse
from fractions import Fraction
import json
from math import isqrt, prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def verify(data):
    require(data['schema'] == 1 and data['log_denominator'] == 1000, 'schema')

    def weight(q):
        if q == 2:
            return Fraction(1, 4)
        if q == 3:
            return Fraction(3, 8)
        m = data['log_numerators'][str(q)]
        require(isinstance(m, int) and 1 <= m <= 10000, 'log numerator')
        require(2 ** (m - 1) < q ** 1000 <= 2 ** m, 'log witness')
        return Fraction(m, 1000 * q)

    expected = []
    for p in range(2, 128):
        if prime(p):
            for d in range(1, 8):
                if 5 <= p ** d < 128:
                    expected.append((p ** d, p, d))
    rows = data['rows']
    require(sorted(expected) == [(r['k'], r['p'], r['d']) for r in rows], 'coverage')
    for row in rows:
        k, p, d = row['k'], row['p'], row['d']
        factors = {int(q): e for q, e in row['gl_factors'].items()}
        require(all(prime(q) and isinstance(e, int) and e > 0
                    for q, e in factors.items()), 'prime factorization')
        require(prod(q ** e for q, e in factors.items()) ==
                prod(k - p ** i for i in range(d)), 'GL order')
        charge = weight(p) + sum(e * weight(q) for q, e in factors.items())
        require(Fraction(*row['charge']) == charge, 'charge')
        require(Fraction(*row['margin']) == Fraction(k - k % 2, 8) - charge, 'margin')
    require([r['k'] for r in rows if Fraction(*r['margin']) <= 0] ==
            [5, 7, 8, 9, 16, 32], 'exception list')
    return len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    args = parser.parse_args()
    count = verify(json.loads(args.certificate.read_text()))
    print(f'VERIFIED arithmetic: {count} rows, exact order/log witnesses and complete scope')


if __name__ == '__main__':
    main()
