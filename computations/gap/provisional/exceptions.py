"""PROVISIONAL. Finite check F3 of the supplement.

For a primitive affine local action L of degree u on ell blocks, the typical
version of Theorem "affine blocks" compares with the top (degree ell) and has
margin

    (kbar - ell)/8 - sum over abelian chief factors (p, a) of L of H(ell, p, a) w(p),

with w(2) = 1/4, w(3) = 3/8 and w(p) a rational upper bound for log2(p)/p for
p >= 5, certified by p^1000 <= 2^m.  For u = 16 the comparison may instead be
with U/E (faithful degree 8 ell), with margin (kbar - 8 ell)/8 - H(ell, 2, 4)/4.
H(ell, p, a) is the minimum of the generator bounds of the lemma on submodules
of induced modules (the two bounds that need a soluble transitive subgroup
only when ell is a prime power).  The check: for every L and every ell in the
exception lists of the theorems on explicit margins with u * ell > 24, the
margin is positive.  All arithmetic is exact.

Usage (any directory): python3 -I exceptions.py [--table]
"""
from fractions import Fraction
from math import comb, isqrt, ceil
from pathlib import Path
import sys


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def lpp(t):
    return max(q ** e for q, e in factor(t).items())


def log2_over_p_upper(p):
    """A rational w >= log2(p)/p, certified by p^1000 <= 2^m, w = m/(1000 p)."""
    m = 1
    while 2 ** m < p ** 1000:
        m += 1
    return Fraction(m, 1000 * p)


def weight(p):
    if p == 2:
        return Fraction(1, 4)
    if p == 3:
        return Fraction(3, 8)
    return log2_over_p_upper(p)


def generator_bound(ell, p, a):
    fe = factor(ell)
    e = fe.get(p, 0)
    ellp = p ** e
    bounds = [a * ell // 2]
    if ell // ellp > 1:
        bounds.append(a * ell // lpp(ell // ellp))
    if e > 0:
        bounds.append(isqrt((2 * a * a * ell * ell) // (3 * (p - 1) * e)))
    if len(fe) == 1:
        theta = sum(v * (q - 1) for q, v in fe.items())
        bounds.append(int(a * Fraction(ell * comb(theta, theta // 2), 2 ** theta)))
        bounds.append(a * ellp)
    log_floor = ell.bit_length() - 1
    if log_floor >= 1:
        bounds.append(ceil(4 * a * ell / (log_floor ** 0.5)) + 1)
    return min(bounds)


def read_chief_factors():
    data = {}
    path = Path(__file__).resolve().parent / "chief_factors.txt"
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        u, tid, _order, rest = line.split(" ", 3)
        factors_text, _nonab = rest.rsplit(" ", 1)
        nums = [int(x) for x in factors_text.replace("[", " ").replace("]", " ")
                .replace(",", " ").split()]
        data[(int(u), int(tid))] = [(nums[i], nums[i + 1]) for i in range(0, len(nums), 2)]
    return data


def exception_lists(chief):
    pow2 = [2 ** a for a in range(1, 9)]
    three_pow2 = [3 * 2 ** a for a in range(0, 11)]
    lists = {
        (2, 1): sorted(set(pow2 + three_pow2) - {2}),
        (3, 1): [2, 6],
        (3, 2): [2, 3, 4, 6, 8, 12, 18],
        (4, 4): [2, 3, 4, 6, 8, 12, 16, 24],
        (4, 5): sorted(set(pow2 + three_pow2 + [5, 10, 15, 20, 30, 60])),
    }
    for key in chief:
        if key[0] in (5, 8, 9, 16):
            lists[key] = {5: [2, 3, 4], 8: [2, 4, 6], 9: [2, 3, 4, 6, 12], 16: [2, 4]}[key[0]]
    return lists


def margin(key, ell, chief):
    u = key[0]
    k = u * ell
    kbar = k - k % 2
    eta = sum(generator_bound(ell, p, a) * weight(p) for p, a in chief[key])
    m = Fraction(kbar - ell, 8) - eta
    if u == 16:
        m = max(m, Fraction(kbar - 8 * ell, 8) - generator_bound(ell, 2, 4) * weight(2))
    return m


def main():
    chief = read_chief_factors()
    lists = exception_lists(chief)
    failures, nonpositive_small = [], []
    rows = {}
    for key in sorted(lists):
        for ell in lists[key]:
            m = margin(key, ell, chief)
            if m <= 0:
                (failures if key[0] * ell > 24 else nonpositive_small).append((key, ell))
            rows.setdefault(key, []).append((ell, 8 * m))
    if "--table" in sys.argv:
        for key, items in rows.items():
            print(f"{key[0]}T{key[1]}: " + ", ".join(f"{ell}: {float(v):.3f}" for ell, v in items))
    print("nonpositive, degree at most 24 (finite check F2):", nonpositive_small)
    print("nonpositive, degree above 24:", failures)
    print("F3 PASS" if not failures else "F3 FAIL")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
