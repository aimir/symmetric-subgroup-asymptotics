#!/usr/bin/env python3
"""Chains for the normal quotients of the transitive 2-groups of degree 8,
using only the Python standard library.

--pilot checks only two explicit regular order-eight groups.
--produce enumerates all subgroups of the explicit Sylow 2-subgroup of S8,
then writes concrete chains and a certificate. Root orchestration required.
--verify FILE replays a supplied certificate, including exhaustive subgroup
coverage, without GAP, a group catalogue, MeatAxe, or floating arithmetic.
"""
import argparse
from collections import deque
from itertools import permutations, product
import hashlib
import json
from pathlib import Path
import time

if not __debug__:
    raise RuntimeError('Run this verifier without Python -O; assertion checks are required.')


DEGREE = 8
IDENTITY = tuple(range(DEGREE))


def compose(a, b):
    return tuple(a[b[i]] for i in range(DEGREE))


def inverse(a):
    out = [0] * DEGREE
    for i, j in enumerate(a):
        out[j] = i
    return tuple(out)


def cycle_permutation(*cycles):
    out = list(IDENTITY)
    for cycle in cycles:
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            out[i - 1] = j - 1
    return tuple(out)


P_GENERATORS = (
    cycle_permutation((1, 2)),
    cycle_permutation((1, 3), (2, 4)),
    cycle_permutation((1, 5), (2, 6), (3, 7), (4, 8)),
)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask_of(elements):
    answer = 0
    for x in elements:
        answer |= 1 << x
    return answer


def hmask(mask):
    return hex(mask)


def rank_binary(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot in pivots:
                row ^= pivots[pivot]
            else:
                pivots[pivot] = row
                break
    return len(pivots)


class Sylow:
    def __init__(self):
        found, queue = {IDENTITY}, deque([IDENTITY])
        while queue:
            x = queue.popleft()
            for generator in P_GENERATORS:
                y = compose(x, generator)
                if y not in found:
                    found.add(y)
                    queue.append(y)
        self.perms = sorted(found)
        assert len(self.perms) == 128
        self.index = {p: i for i, p in enumerate(self.perms)}
        self.one = self.index[IDENTITY]
        self.trivial = 1 << self.one
        self.full = (1 << len(self.perms)) - 1
        self.gens = tuple(self.index[g] for g in P_GENERATORS)
        self.mul = [[self.index[compose(a, b)] for b in self.perms]
                    for a in self.perms]
        self.inv = [self.index[inverse(a)] for a in self.perms]
        self.conj = [[self.mul[self.mul[self.inv[g]][x]][g]
                      for x in range(128)] for g in range(128)]
        self.square = [self.mul[x][x] for x in range(128)]
        self.critical = self.explicit_critical()
        # 128 is the largest power of two dividing 8!: P is a Sylow subgroup.
        factorial8 = 40320
        assert factorial8 % 128 == 0 and factorial8 % 256 != 0

    def explicit_critical(self):
        actions = []
        for a, b, c, d, e in product(range(2), repeat=5):
            action = []
            for point in range(8):
                x, y, z = point >> 2, (point >> 1) & 1, point & 1
                action.append(((x ^ a) << 2) | ((y ^ b) << 1)
                              | (z ^ c ^ (d & x) ^ (e & y)))
            actions.append(self.index[tuple(action)])
        result = mask_of(actions)
        assert result.bit_count() == 32 and self.transitive(result)
        assert all(self.mul[x][y] in set(bits(result)) for x in bits(result) for y in bits(result))
        assert self.centre(result).bit_count() == 2
        assert sum(self.square[x] == self.one for x in bits(result)) == 20
        return result

    def generated(self, generators):
        known, queue = self.trivial, deque([self.one])
        while queue:
            x = queue.popleft()
            for g in generators:
                y = self.mul[x][g]
                if not (known >> y) & 1:
                    known |= 1 << y
                    queue.append(y)
        return known

    def adjoin(self, subgroup, generators, x):
        known, queue = subgroup, deque()
        for h in bits(subgroup):
            y = self.mul[h][x]
            if not (known >> y) & 1:
                known |= 1 << y
                queue.append(y)
        extended = tuple(generators) + (x,)
        while queue:
            y = queue.popleft()
            for g in extended:
                z = self.mul[y][g]
                if not (known >> z) & 1:
                    known |= 1 << z
                    queue.append(z)
        return known

    def coset_representatives_outside(self, subgroup, domain):
        remaining = domain & ~subgroup
        elements = tuple(bits(subgroup))
        while remaining:
            x = (remaining & -remaining).bit_length() - 1
            yield x
            remaining &= ~mask_of(self.mul[h][x] for h in elements)

    def enumerate_subgroups(self, domain):
        known = {self.trivial: ()}
        queue = deque([self.trivial])
        while queue:
            subgroup = queue.popleft()
            gens = known[subgroup]
            for x in self.coset_representatives_outside(subgroup, domain):
                new = self.adjoin(subgroup, gens, x)
                assert new & ~domain == 0
                if new not in known:
                    known[new] = gens + (x,)
                    queue.append(new)
        return known

    def conjugate(self, subgroup, g):
        return mask_of(self.conj[g][x] for x in bits(subgroup))

    def normal(self, subgroup, ambient_generators):
        return all(self.conjugate(subgroup, g) == subgroup for g in ambient_generators)

    def transitive(self, subgroup):
        return {self.perms[g][0] for g in bits(subgroup)} == set(range(8))

    def centre(self, subgroup):
        elements = tuple(bits(subgroup))
        return mask_of(x for x in elements
                       if all(self.mul[x][y] == self.mul[y][x] for y in elements))

    def subgroup_classes(self, groups):
        remaining, answer = set(groups), []
        while remaining:
            representative = min(remaining)
            orbit = {}
            for g in range(128):
                orbit.setdefault(self.conjugate(representative, g), g)
            assert set(orbit) <= remaining
            remaining.difference_update(orbit)
            answer.append((representative, orbit))
        return answer

    def critical_transporter(self, subgroup, generators):
        if subgroup == self.critical:
            return IDENTITY
        if subgroup.bit_count() != 32 or self.centre(subgroup).bit_count() != 2:
            return None
        if sum(self.square[x] == self.one for x in bits(subgroup)) != 20:
            return None
        target = {self.perms[x] for x in bits(self.critical)}
        # Both groups are transitive: if conjugate, a conjugator can fix point 0.
        for tail in permutations(range(1, 8)):
            transporter = (0,) + tail
            inv = inverse(transporter)
            if all(compose(compose(inv, self.perms[g]), transporter) in target
                   for g in generators):
                return transporter
        return None

    def normal_subgroups(self, ambient, groups):
        return sorted((n for n in groups if n & ~ambient == 0
                       and self.normal(n, groups[ambient])),
                      key=lambda n: (n.bit_count(), n))

    def elementary_layer(self, lower, upper):
        return lower != upper and lower & ~upper == 0 and all(
            (lower >> self.square[x]) & 1 for x in bits(upper))

    def fixed_coset_dimension(self, lower, upper, ambient_generators):
        fixed_elements = sum(all((lower >> self.mul[self.inv[x]][self.conj[g][x]]) & 1
                                 for g in ambient_generators) for x in bits(upper))
        assert fixed_elements % lower.bit_count() == 0
        fixed_cosets = fixed_elements // lower.bit_count()
        assert fixed_cosets > 0 and fixed_cosets & (fixed_cosets - 1) == 0
        return fixed_cosets.bit_length() - 1

    def layer_witness(self, lower, upper, ambient_generators):
        assert self.elementary_layer(lower, upper)
        coordinates = {x: 0 for x in bits(lower)}
        basis = []
        for x in bits(upper):
            if x in coordinates:
                continue
            bit = 1 << len(basis)
            basis.append(x)
            old = list(coordinates.items())
            for y, coefficient in old:
                z = self.mul[y][x]
                assert z not in coordinates
                coordinates[z] = coefficient | bit
        assert set(coordinates) == set(bits(upper))
        dimension = len(basis)
        assert upper.bit_count() == lower.bit_count() * (1 << dimension)
        matrices = [[coordinates[self.conj[g][x]] for x in basis]
                    for g in ambient_generators]
        equations = []
        for columns in matrices:
            for i in range(dimension):
                equations.append(sum((((col >> i) & 1) ^ int(i == j)) << j
                                     for j, col in enumerate(columns)))
        nullity = dimension - rank_binary(equations)
        assert nullity == self.fixed_coset_dimension(lower, upper, ambient_generators)
        return {'basis': basis, 'dimension': dimension,
                'conjugation_matrix_columns': matrices, 'fixed_dimension': nullity}

    def block_systems(self, ambient, groups):
        stabilizer = mask_of(g for g in bits(ambient) if self.perms[g][0] == 0)
        systems = {}
        for overgroup in groups:
            if stabilizer & ~overgroup or overgroup & ~ambient:
                continue
            block = {self.perms[g][0] for g in bits(overgroup)}
            partition = tuple(sorted({sum(1 << self.perms[g][i] for i in block)
                                      for g in bits(ambient)}))
            assert sum(partition) == 255
            assert all(a & b == 0 for i, a in enumerate(partition) for b in partition[i+1:])
            kernel = self.block_kernel(ambient, partition)
            systems[partition] = kernel
        assert tuple(1 << i for i in range(8)) in systems
        return sorted(systems.items())

    def block_kernel(self, ambient, partition):
        return mask_of(g for g in bits(ambient) if all(
            sum(1 << self.perms[g][i] for i in bits(block)) == block for block in partition))

    def chains(self, ambient, groups):
        normals = self.normal_subgroups(ambient, groups)
        systems = self.block_systems(ambient, groups)
        generators = groups[ambient]
        tops, edges = {}, {}
        for normal in normals:
            if normal == ambient:
                tops[normal] = (0, ())
            else:
                tops[normal] = min((len(partition), partition)
                                  for partition, kernel in systems if kernel & ~normal == 0)
        for i, lower in enumerate(normals):
            for upper in normals[i+1:]:
                if self.elementary_layer(lower, upper):
                    edges[lower, upper] = 2 * self.fixed_coset_dimension(lower, upper, generators)
        rows = []
        for start in normals:
            distances, paths = {start: 0}, {start: [start]}
            for upper in normals:
                for lower in normals:
                    if lower in distances and (lower, upper) in edges:
                        candidate = distances[lower] + edges[lower, upper]
                        if candidate < distances.get(upper, 1000000):
                            distances[upper] = candidate
                            paths[upper] = paths[lower] + [upper]
            terminal = min(distances, key=lambda n: (distances[n]+tops[n][0], n))
            cost = distances[terminal] + tops[terminal][0]
            assert cost <= 6, ('chain failure', ambient, start, cost)
            path = paths[terminal]
            layers = [self.layer_witness(lower, upper, generators)
                      for lower, upper in zip(path, path[1:])]
            rows.append({'normal': hmask(start), 'chain': list(map(hmask, path)),
                         'layers': layers, 'terminal_blocks': list(tops[terminal][1]),
                         'cost': cost})
        return rows


def verify_chain_rows(P, ambient, groups, rows):
    normals = P.normal_subgroups(ambient, groups)
    assert sorted(int(row['normal'], 16) for row in rows) == sorted(normals)
    for row in rows:
        chain = [int(n, 16) for n in row['chain']]
        assert chain and chain[0] == int(row['normal'], 16)
        assert len(row['layers']) == len(chain) - 1
        assert all(n in normals for n in chain)
        cost = 0
        for lower, upper, witness in zip(chain, chain[1:], row['layers']):
            assert lower.bit_count() < upper.bit_count()
            assert P.elementary_layer(lower, upper)
            expected = P.layer_witness(lower, upper, groups[ambient])
            assert witness == expected
            cost += 2 * witness['fixed_dimension']
        partition = tuple(row['terminal_blocks'])
        if not partition:
            assert chain[-1] == ambient
        else:
            assert all(0 < block < 256 for block in partition)
            assert sum(partition) == 255
            assert all(a & b == 0 for i, a in enumerate(partition) for b in partition[i+1:])
            part_set = set(partition)
            assert len(part_set) == len(partition)
            for g in groups[ambient]:
                assert {sum(1 << P.perms[g][i] for i in bits(block))
                        for block in partition} == part_set
            kernel = P.block_kernel(ambient, partition)
            assert kernel & ~chain[-1] == 0
            cost += len(partition)
        assert cost == row['cost'] <= 6


def produce(P):
    groups = P.enumerate_subgroups(P.full)
    assert len(groups) == 576
    classes = P.subgroup_classes(groups)
    assert len(classes) == 177
    class_rows, transitive = [], []
    for representative, orbit in classes:
        class_rows.append({'representative': hmask(representative),
                           'members': [[hmask(h), g] for h, g in sorted(orbit.items())]})
        if P.transitive(representative):
            transitive.append(representative)
    assert len(transitive) == 35
    proofs, excluded = [], []
    for ambient in transitive:
        transporter = P.critical_transporter(ambient, groups[ambient])
        if transporter is not None:
            excluded.append({'group': hmask(ambient), 'to_critical': list(transporter)})
        else:
            proofs.append({'group': hmask(ambient), 'quotients': P.chains(ambient, groups)})
    assert len(excluded) == 1 and len(proofs) == 34
    assert sum(len(row['quotients']) for row in proofs) == 470
    return {'schema': 'f1-sylow-direct-replay-v1', 'degree': 8,
            'sylow_permutations': [list(p) for p in P.perms],
            'critical_group': hmask(P.critical),
            'subgroups': [{'mask': hmask(h), 'generators': list(gens)}
                          for h, gens in sorted(groups.items(), key=lambda pair: (pair[0].bit_count(), pair[0]))],
            'P_conjugacy_classes': class_rows,
            'critical_exclusions': excluded, 'noncritical_proofs': proofs}


def verify(P, certificate):
    assert certificate['schema'] == 'f1-sylow-direct-replay-v1' and certificate['degree'] == 8
    assert certificate['sylow_permutations'] == [list(p) for p in P.perms]
    assert int(certificate['critical_group'], 16) == P.critical
    groups = {}
    for row in certificate['subgroups']:
        subgroup, generators = int(row['mask'], 16), tuple(row['generators'])
        assert subgroup not in groups and subgroup & ~P.full == 0
        assert all(isinstance(g, int) and 0 <= g < 128 for g in generators)
        assert P.generated(generators) == subgroup
        groups[subgroup] = generators
    assert P.trivial in groups and P.full in groups and len(groups) == 576
    # Completeness: every subgroup adjunction is represented, not merely sampled.
    adjunctions = 0
    for subgroup, generators in groups.items():
        for x in P.coset_representatives_outside(subgroup, P.full):
            assert P.adjoin(subgroup, generators, x) in groups
            adjunctions += 1
    covered, transitive = set(), set()
    for row in certificate['P_conjugacy_classes']:
        representative = int(row['representative'], 16)
        assert representative in groups
        orbit = {P.conjugate(representative, g) for g in range(128)}
        supplied = {}
        for mask, transporter in row['members']:
            member = int(mask, 16)
            assert member in groups and member not in supplied
            assert 0 <= transporter < 128
            assert P.conjugate(representative, transporter) == member
            supplied[member] = transporter
        assert set(supplied) == orbit and not (orbit & covered)
        covered.update(orbit)
        if P.transitive(representative):
            transitive.add(representative)
    assert covered == set(groups) and len(certificate['P_conjugacy_classes']) == 177
    assert len(transitive) == 35
    claimed = set()
    target = {P.perms[x] for x in bits(P.critical)}
    for row in certificate['critical_exclusions']:
        ambient = int(row['group'], 16)
        assert ambient in transitive and ambient not in claimed
        transporter = tuple(row['to_critical'])
        assert sorted(transporter) == list(range(8))
        inv = inverse(transporter)
        assert {compose(compose(inv, P.perms[x]), transporter) for x in bits(ambient)} == target
        claimed.add(ambient)
    quotient_rows = 0
    for row in certificate['noncritical_proofs']:
        ambient = int(row['group'], 16)
        assert ambient in transitive and ambient not in claimed
        verify_chain_rows(P, ambient, groups, row['quotients'])
        quotient_rows += len(row['quotients'])
        claimed.add(ambient)
    assert claimed == transitive
    assert len(certificate['critical_exclusions']) == 1
    assert len(certificate['noncritical_proofs']) == 34 and quotient_rows == 470
    return {'status': 'PASS', 'sylow_order': 128, 'all_subgroups': len(groups),
            'adjunctions_checked': adjunctions, 'P_conjugacy_classes': 177,
            'transitive_P_classes': 35, 'critical_P_classes': 1,
            'noncritical_P_classes': 34, 'normal_quotients': quotient_rows,
            'maximum_chain_cost': max(q['cost'] for row in certificate['noncritical_proofs']
                                      for q in row['quotients'])}


def pilot(P):
    regular_abelian = P.generated(tuple(P.index[tuple(i ^ bit for i in range(8))]
                                       for bit in (1, 2, 4)))
    cyclic_generator = next(x for x in range(128)
                            if P.generated((x,)).bit_count() == 8)
    regular_cyclic = P.generated((cyclic_generator,))
    answer = []
    for name, ambient in [('regular_C8', regular_cyclic), ('regular_C2_cubed', regular_abelian)]:
        assert ambient.bit_count() == 8 and P.transitive(ambient)
        groups = P.enumerate_subgroups(ambient)
        rows = P.chains(ambient, groups)
        verify_chain_rows(P, ambient, groups, rows)
        answer.append({'name': name, 'subgroups': len(groups), 'normal_quotients': len(rows),
                       'maximum_cost': max(row['cost'] for row in rows), 'quotients': rows})
    return {'status': 'PASS', 'scope': 'Only two regular groups of order eight; not the full check.',
            'cases': answer}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--pilot', action='store_true')
    mode.add_argument('--produce', action='store_true')
    mode.add_argument('--verify', type=Path)
    parser.add_argument('--outdir', type=Path, required=True)
    args = parser.parse_args()
    started = time.monotonic()
    P = Sylow()
    args.outdir.mkdir(parents=True, exist_ok=True)
    if args.pilot:
        result = pilot(P)
        filename = 'pilot_receipt.json'
    elif args.produce:
        certificate = produce(P)
        target = args.outdir / 'certificate.json'
        target.write_text(json.dumps(certificate, indent=2)+'\n')
        # Candidate production alone is never reported as replay verification.
        result = {'status': 'PRODUCED_UNREPLAYED', 'certificate': str(target),
                  'certificate_sha256': hashlib.sha256(target.read_bytes()).hexdigest(),
                  'all_subgroups': len(certificate['subgroups']),
                  'normal_quotients': sum(len(r['quotients']) for r in certificate['noncritical_proofs'])}
        filename = 'producer_receipt.json'
    else:
        certificate = json.loads(args.verify.read_text())
        result = verify(P, certificate)
        result['certificate_sha256'] = hashlib.sha256(args.verify.read_bytes()).hexdigest()
        filename = 'verifier_receipt.json'
    result.update(elapsed_seconds=time.monotonic()-started,
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  GAP_calls=0, external_packages=[], exact_arithmetic=True)
    (args.outdir/filename).write_text(json.dumps(result, indent=2)+'\n')
    summary = {k: v for k, v in result.items() if k != 'cases'}
    if 'cases' in result:
        summary['cases'] = [{k: v for k, v in row.items() if k != 'quotients'} for row in result['cases']]
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
