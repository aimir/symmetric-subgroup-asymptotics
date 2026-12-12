#!/usr/bin/env python3
"""Independent prime-field module certificate verifier; Python standard library.

No GAP, MeatAxe, floating point, or unverified irreducibility flag is used.
The caller must separately bind the input action matrices to the group layer.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path


class CertificateError(ValueError):
    pass


def require(test, message):
    if not test:
        raise CertificateError(message)


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def matrix(value, n, m, p, label):
    require(isinstance(value, list) and len(value) == n, f'{label}: row count')
    require(all(isinstance(row, list) and len(row) == m for row in value),
            f'{label}: column count')
    require(all(type(x) is int and 0 <= x < p for row in value for x in row),
            f'{label}: entries must be canonical integers in F_{p}')
    return value


def matmul(a, b, p):
    nr, inner, nc = len(a), len(b), len(b[0])
    require(len(a[0]) == inner, 'matrix multiplication dimensions')
    if p == 2:
        bits = [sum(x << j for j, x in enumerate(row)) for row in b]
        result = []
        for row in a:
            v = 0
            for j, x in enumerate(row):
                if x:
                    v ^= bits[j]
            result.append([(v >> j) & 1 for j in range(nc)])
        return result
    result = []
    for row in a:
        out = [0]*nc
        for i, x in enumerate(row):
            if x:
                for j, y in enumerate(b[i]):
                    out[j] += x*y
        result.append([x % p for x in out])
    return result


def inverse(a, p):
    n = len(a)
    rows = [list(row)+unit for row, unit in zip(a, identity(n))]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        require(pivot is not None, 'singular action or basis matrix')
        rows[j], rows[pivot] = rows[pivot], rows[j]
        inv = pow(rows[j][j], -1, p)
        rows[j] = [(x*inv) % p for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                c = rows[i][j]
                rows[i] = [(x-c*y) % p for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


class RowBasis:
    """Streaming exact rank, bit-packed in characteristic two."""
    def __init__(self, p, width):
        self.p, self.width, self.rows = p, width, {}

    def add(self, vector):
        if self.p == 2:
            v = vector if isinstance(vector, int) else sum(x << i for i, x in enumerate(vector))
            while v:
                pivot = (v & -v).bit_length()-1
                if pivot not in self.rows:
                    self.rows[pivot] = v
                    return True
                v ^= self.rows[pivot]
            return False
        v = list(vector)
        for pivot in range(self.width):
            if not v[pivot]:
                continue
            if pivot not in self.rows:
                inv = pow(v[pivot], -1, self.p)
                self.rows[pivot] = [(x*inv) % self.p for x in v]
                return True
            c, row = v[pivot], self.rows[pivot]
            for j in range(pivot, self.width):
                v[j] = (v[j]-c*row[j]) % self.p
        return False


def hom_dimension(source, target, p):
    """dim Hom(source,target), row actions S_i X = X T_i."""
    require(len(source) == len(target), 'different ordered generator counts')
    d, n = len(source[0]), len(target[0])
    rank = RowBasis(p, d*n)
    for s, t in zip(source, target):
        for i in range(d):
            for j in range(n):
                if p == 2:
                    row = 0
                    for u in range(d):
                        if s[i][u]:
                            row ^= 1 << (u*n+j)
                    for v in range(n):
                        if t[v][j]:
                            row ^= 1 << (i*n+v)
                else:
                    row = [0]*(d*n)
                    for u in range(d):
                        row[u*n+j] = s[i][u]
                    for v in range(n):
                        pos = i*n+v
                        row[pos] = (row[pos]-t[v][j]) % p
                rank.add(row)
    return d*n-len(rank.rows)


def trim(f):
    f = list(f)
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_mod(a, f, p):
    a = trim(a)
    inv = pow(f[-1], -1, p)
    while len(a) >= len(f):
        c, shift = a[-1]*inv % p, len(a)-len(f)
        for i, x in enumerate(f):
            a[i+shift] = (a[i+shift]-c*x) % p
        a = trim(a)
    return a


def poly_mulmod(a, b, f, p):
    out = [0]*max(0, len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] = (out[i+j]+x*y) % p
    return poly_mod(out, f, p)


def poly_power(a, e, f, p):
    result = [1]
    while e:
        if e & 1:
            result = poly_mulmod(result, a, f, p)
        a = poly_mulmod(a, a, f, p)
        e //= 2
    return result


def poly_sub(a, b, p):
    return trim([((a[i] if i < len(a) else 0)-(b[i] if i < len(b) else 0)) % p
                 for i in range(max(len(a), len(b)))])


def poly_gcd(a, b, p):
    while b:
        a, b = b, poly_mod(a, b, p)
    if not a:
        return []
    inv = pow(a[-1], -1, p)
    return [(inv*x) % p for x in a]


def irreducible_polynomial(f, p):
    """Rabin criterion, with all lower half-degree gcds (small degree ≤24)."""
    e = len(f)-1
    require(e >= 1 and f[-1] == 1, 'field polynomial is not monic of positive degree')
    x, power = poly_mod([0, 1], f, p), poly_mod([0, 1], f, p)
    for i in range(1, e+1):
        power = poly_power(power, p, f, p)
        if i <= e//2:
            require(poly_gcd(f, poly_sub(power, x, p), p) == [1],
                    'field polynomial has a proper factor')
    require(power == x, 'field polynomial fails Frobenius condition')


def verify_simple(actions, witness, p):
    d = len(actions[0])
    e = witness.get('field_degree')
    require(type(e) is int and 1 <= e <= d and d % e == 0,
            'invalid commuting-field degree')
    if e > 1:
        z = matrix(witness.get('field_generator'), d, d, p, 'field generator')
        f = witness.get('field_polynomial')
        require(isinstance(f, list) and len(f) == e+1 and
                all(type(x) is int and 0 <= x < p for x in f),
                'invalid field polynomial coefficients')
        irreducible_polynomial(f, p)
        for a in actions:
            require(matmul(z, a, p) == matmul(a, z, p),
                    'field generator does not commute with an action')
        value = [[0]*d for _ in range(d)]
        unit = identity(d)
        for coefficient in reversed(f):
            value = matmul(value, z, p)
            if coefficient:
                value = [[(v+coefficient*u) % p for v, u in zip(vrow, urow)]
                         for vrow, urow in zip(value, unit)]
        require(not any(x for row in value for x in row), 'field polynomial does not annihilate generator')
    words = witness.get('algebra_words')
    target_rank = d*d//e
    require(isinstance(words, list) and len(words) == target_rank-1,
            'wrong number of algebra-word witnesses')
    algebra = [identity(d)]
    rank = RowBasis(p, d*d)
    rank.add([x for row in algebra[0] for x in row])
    for number, pair in enumerate(words, 1):
        require(isinstance(pair, list) and len(pair) == 2 and
                all(type(x) is int for x in pair), 'invalid word DAG node')
        parent, generator = pair
        require(0 <= parent < number and 0 <= generator < len(actions),
                'word DAG is not topologically ordered or generator is invalid')
        a = matmul(algebra[parent], actions[generator], p)
        require(rank.add([x for row in a for x in row]),
                'algebra word witnesses are linearly dependent')
        algebra.append(a)
    require(len(rank.rows) == target_rank, 'wrong generated-algebra dimension')
    # A is contained in End_F(p^e)(V), whose dimension is d²/e.
    # These independent words fill that algebra, proving simplicity.
    return {'dimension': d, 'endomorphism_dimension': e,
            'algebra_dimension': target_rank}


def action_digest(p, matrices):
    data = json.dumps({'p': p, 'matrices': matrices}, sort_keys=True, separators=(',', ':'))
    return hashlib.sha256(data.encode()).hexdigest()


def verify_module(cert, max_dimension=24):
    require(isinstance(cert, dict) and cert.get('format') == 'degree24-module-v1', 'unsupported module format')
    p = cert.get('p')
    require(type(p) is int and p in (2, 3), 'only prime fields 2 and 3 are supported')
    actions = cert.get('matrices')
    require(isinstance(actions, list) and len(actions) >= 1, 'empty action list')
    n = len(actions[0])
    require(1 <= n <= max_dimension, 'module dimension outside selected limit')
    for i, a in enumerate(actions):
        matrix(a, n, n, p, f'action {i}')
        inverse(a, p)
    basis = matrix(cert.get('basis'), n, n, p, 'adapted basis')
    inv = inverse(basis, p)
    transformed = [matmul(matmul(basis, a, p), inv, p) for a in actions]
    cuts = cert.get('cuts')
    require(isinstance(cuts, list) and cuts and all(type(x) is int for x in cuts)
            and cuts == sorted(set(cuts)) and cuts[0] > 0 and cuts[-1] == n,
            'cuts must strictly increase from a positive dimension to n')
    witnesses = cert.get('factors')
    require(isinstance(witnesses, list) and len(witnesses) == len(cuts),
            'one simplicity witness is required for each factor')
    factors, simple_data, start = [], [], 0
    for cut, witness in zip(cuts, witnesses):
        require(all(a[i][j] == 0 for a in transformed for i in range(cut)
                    for j in range(cut, n)), 'claimed prefix is not invariant')
        fs = [[row[start:cut] for row in a[start:cut]] for a in transformed]
        simple_data.append(verify_simple(fs, witness, p))
        factors.append(fs)
        start = cut
    hom_to_module = [hom_dimension(fs, actions, p) for fs in factors]
    cross_hom = [[hom_dimension(x, y, p) if len(x[0]) == len(y[0]) else 0
                  for y in factors] for x in factors]
    for i, info in enumerate(simple_data):
        require(cross_hom[i][i] == info['endomorphism_dimension'],
                'endomorphism dimension disagrees with irreducibility certificate')
    mu = max(Fraction(h, len(fs[0])) for h, fs in zip(hom_to_module, factors))
    cap = max(Fraction(sum(row), len(fs[0])) for row, fs in zip(cross_hom, factors))
    require(mu <= cap, 'exact mu exceeds the composition-factor cap')
    for key, value in [('claimed_mu', mu), ('claimed_mu_all', cap)]:
        if key in cert:
            claim = cert[key]
            require(isinstance(claim, list) and len(claim) == 2 and
                    all(type(x) is int for x in claim) and claim[1] > 0,
                    f'{key}: invalid rational encoding')
            require(Fraction(*claim) == value, f'{key}: incorrect value')
    return {'status': 'PASS', 'p': p, 'dimension': n, 'generator_count': len(actions),
            'action_sha256': action_digest(p, actions), 'simple_factors': simple_data,
            'hom_to_module': hom_to_module, 'cross_hom': cross_hom,
            'mu': [mu.numerator, mu.denominator],
            'mu_all': [cap.numerator, cap.denominator],
            'scope': 'Module arithmetic only; group-layer binding must be verified separately.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--receipt', required=True, type=Path)
    parser.add_argument('--max-dimension', type=int, default=24)
    args = parser.parse_args()
    raw = args.certificate.read_bytes()
    result = verify_module(json.loads(raw), args.max_dimension)
    result['certificate_sha256'] = hashlib.sha256(raw).hexdigest()
    result['verifier_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('status', 'dimension', 'mu', 'mu_all')}))


if __name__ == '__main__':
    main()
