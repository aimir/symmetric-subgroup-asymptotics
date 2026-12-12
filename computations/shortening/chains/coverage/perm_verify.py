"""Exact permutation primitives and deterministic Schreier--Sims.

Permutations are zero-based image tuples. compose(a,b) applies a THEN b,
matching GAP's right-action product. No GAP, SymPy, or element census is
used to determine group order or membership. Temporary strong generators
are constructed as Schreier words in the original generators, so their
membership is established by construction rather than trusted metadata.
"""
from collections import deque
from math import prod


def identity(degree):
    return tuple(range(degree))


def check_perm(value, degree=None):
    p = tuple(value)
    if degree is None:
        degree = len(p)
    if len(p) != degree or sorted(p) != list(range(degree)):
        raise ValueError("invalid permutation image list")
    return p


def compose(a, b):
    if len(a) != len(b):
        raise ValueError("permutation degree mismatch")
    return tuple(b[x] for x in a)


def inverse(a):
    ans = [0] * len(a)
    for i, x in enumerate(a):
        ans[x] = i
    return tuple(ans)


def power(a, exponent):
    if exponent < 0:
        return power(inverse(a), -exponent)
    ans = identity(len(a))
    while exponent:
        if exponent & 1:
            ans = compose(ans, a)
        a = compose(a, a)
        exponent >>= 1
    return ans


def conjugate(a, by):
    return compose(compose(inverse(by), a), by)


def commutator(a, b):
    return compose(compose(compose(inverse(a), inverse(b)), a), b)


def first_moved(a):
    return next((i for i, x in enumerate(a) if i != x), len(a))


class PermGroup:
    """An exact group with a complete deterministic stabilizer chain.

    The fixed base is 0,...,degree-1. Each missing Schreier residue is
    inserted as a strong generator. The product of orbit sizes strictly
    increases at every insertion; at termination Schreier's lemma proves
    the stabilizer chain complete. At no point are group elements listed.
    """

    def __init__(self, generators, degree=None):
        raw = list(generators)
        if degree is None:
            if not raw:
                raise ValueError("degree required for an empty generator list")
            degree = len(raw[0])
        self.degree = degree
        self.identity = identity(degree)
        self.generators = tuple(dict.fromkeys(check_perm(g, degree) for g in raw
                                             if tuple(g) != self.identity))
        strong = list(self.generators)
        self.schreier_checks = 0
        self.insertions = 0
        last_order = 0
        while True:
            levels = self._build_levels(strong)
            current_order = prod(len(level["transversal"]) for level in levels)
            if current_order <= last_order:
                raise AssertionError("stabilizer-chain progress invariant failed")
            last_order = current_order
            missing = None
            for i, level in enumerate(levels):
                trans = level["transversal"]
                inverses = level["inverse_transversal"]
                for x, tx in trans.items():
                    for g in level["generators"]:
                        self.schreier_checks += 1
                        h = compose(compose(tx, g), inverses[g[x]])
                        if h == self.identity:
                            continue
                        residue = self._sift(h, levels, i + 1)
                        if residue != self.identity:
                            missing = residue
                            break
                    if missing is not None:
                        break
                if missing is not None:
                    break
            if missing is None:
                self.levels = levels
                self.order = current_order
                self.strong_generators = tuple(strong)
                return
            if missing in strong:
                raise AssertionError("a known strong generator failed sifting")
            strong.append(missing)
            self.insertions += 1
            # Every insertion strictly enlarges at least one base orbit.
            if self.insertions > degree * (degree - 1) // 2:
                raise AssertionError("stabilizer-chain insertion bound exceeded")

    def _build_levels(self, strong):
        n, ident = self.degree, self.identity
        levels = []
        depths = [(g, first_moved(g)) for g in strong]
        for i in range(n):
            gens = tuple(g for g, depth in depths if depth >= i)
            trans = {i: ident}
            queue = deque([i])
            while queue:
                x = queue.popleft()
                for g in gens:
                    y = g[x]
                    if y not in trans:
                        trans[y] = compose(trans[x], g)
                        queue.append(y)
            levels.append({"generators": gens, "transversal": trans,
                           "inverse_transversal": {x: inverse(t)
                                                    for x, t in trans.items()}})
        return levels

    @staticmethod
    def _sift(g, levels, start=0):
        for i in range(start, len(levels)):
            tx = levels[i]["inverse_transversal"].get(g[i])
            if tx is None:
                return g
            g = compose(g, tx)
        return g

    def contains(self, permutation):
        p = check_perm(permutation, self.degree)
        return self._sift(p, self.levels) == self.identity

    def contains_group(self, other):
        return self.degree == other.degree and all(self.contains(g)
                                                   for g in other.generators)

    def equal_group(self, other):
        return self.order == other.order and self.contains_group(other)

    def is_normal_subgroup(self, subgroup):
        return self.contains_group(subgroup) and all(
            subgroup.contains(conjugate(h, g))
            for h in subgroup.generators for g in self.generators)

    def stats(self):
        return {"degree": self.degree, "order": self.order,
                "input_generators": len(self.generators),
                "strong_generators": len(self.strong_generators),
                "schreier_insertions": self.insertions,
                "schreier_checks": self.schreier_checks}


def bounded_closure(generators, degree, limit):
    """Return all elements if order<=limit, otherwise None after limit+1."""
    gens = tuple(check_perm(g, degree) for g in generators)
    ident = identity(degree)
    seen, queue = {ident}, deque([ident])
    while queue:
        x = queue.popleft()
        for g in gens:
            y = compose(x, g)
            if y not in seen:
                seen.add(y)
                if len(seen) > limit:
                    return None
                queue.append(y)
    return seen


def orbit(generators, point, action=lambda x, g: g[x]):
    seen, queue = {point}, deque([point])
    while queue:
        x = queue.popleft()
        for g in generators:
            y = action(x, g)
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


def invariant_partition_from_pair(generators, degree, other):
    """Smallest G-invariant equivalence relation identifying 0 and other."""
    parent = list(range(degree))
    sizes = [1] * degree

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        a, b = find(a), find(b)
        if a == b:
            return
        if sizes[a] < sizes[b]:
            a, b = b, a
        parent[b] = a
        sizes[a] += sizes[b]

    start = (0, other)
    seen, queue = {start}, deque([start])
    while queue and sizes[find(0)] < degree:
        a, b = queue.popleft()
        union(a, b)
        for g in generators:
            pair = (g[a], g[b])
            if pair not in seen:
                seen.add(pair)
                queue.append(pair)
    blocks = {}
    for x in range(degree):
        blocks.setdefault(find(x), []).append(x)
    return tuple(sorted(tuple(block) for block in blocks.values()))


def minimal_blocks(generators, degree):
    """All globally least proper nontrivial blocks containing point zero."""
    if orbit(generators, 0) != set(range(degree)):
        raise ValueError("input group is not transitive")
    candidates = set()
    for other in range(1, degree):
        partition = invariant_partition_from_pair(generators, degree, other)
        block = next(b for b in partition if 0 in b)
        if 1 < len(block) < degree:
            candidates.add(block)
    if not candidates:
        return ()
    size = min(map(len, candidates))
    return tuple(sorted(b for b in candidates if len(b) == size))


def block_system(generators, degree, block):
    block = tuple(sorted(block))
    blocks = tuple(sorted(orbit(generators, block,
                               lambda b, g: tuple(sorted(g[x] for x in b)))))
    if sorted(x for b in blocks for x in b) != list(range(degree)):
        raise ValueError("proposed block translates do not partition the points")
    return blocks


def induced_action(generators, blocks):
    positions = {b: i for i, b in enumerate(blocks)}
    return tuple(tuple(positions[tuple(sorted(g[x] for x in b))] for b in blocks)
                 for g in generators)


def block_stabilizer_local_generators(generators, degree, block):
    """Schreier generators on the orbit of blocks, restricted to block."""
    block = tuple(sorted(block))
    trans = {block: identity(degree)}
    queue = deque([block])
    while queue:
        b = queue.popleft()
        for g in generators:
            image = tuple(sorted(g[x] for x in b))
            if image not in trans:
                trans[image] = compose(trans[b], g)
                queue.append(image)
    inverses = {b: inverse(t) for b, t in trans.items()}
    position = {x: i for i, x in enumerate(block)}
    local = set()
    for b, tb in trans.items():
        for g in generators:
            image = tuple(sorted(g[x] for x in b))
            h = compose(compose(tb, g), inverses[image])
            assert set(h[x] for x in block) == set(block)
            local.add(tuple(position[h[x]] for x in block))
    return tuple(sorted(local))


def transitive_is_two_group(generators, degree):
    """Certify by a recursive invariant binary block hierarchy."""
    if degree <= 2:
        return True
    if degree & (degree - 1):
        return False
    blocks = minimal_blocks(generators, degree)
    if not blocks or len(blocks[0]) != 2:
        return False
    partition = block_system(generators, degree, blocks[0])
    return transitive_is_two_group(induced_action(generators, partition), degree // 2)


def disjoint_graph_generators(source, target, source_degree, target_degree):
    if len(source) != len(target):
        raise ValueError("generator-image lists have different lengths")
    return tuple(check_perm(g, source_degree) +
                 tuple(source_degree + x for x in check_perm(h, target_degree))
                 for g, h in zip(source, target))


def verify_quotient_action(source_group, kernel_group, images, target_degree):
    """Verify a generator-image homomorphism and its exact specified kernel.

    The graph projects onto U. Equality of graph and source orders makes
    that projection an isomorphism. Kernel inclusion and its exact order
    then identify the specified normal subgroup, without presentations.
    """
    if not source_group.is_normal_subgroup(kernel_group):
        raise ValueError("specified kernel is not normal in the source")
    if len(images) != len(source_group.generators):
        raise ValueError("use the exact normalized source generator ordering")
    target = PermGroup(images, target_degree)
    graph = PermGroup(disjoint_graph_generators(source_group.generators, images,
                                                source_group.degree, target_degree),
                      source_group.degree + target_degree)
    if graph.order != source_group.order:
        raise ValueError("generator images do not define a homomorphism")
    tail = tuple(range(source_group.degree, source_group.degree + target_degree))
    if not all(graph.contains(g + tail) for g in kernel_group.generators):
        raise ValueError("specified kernel has nontrivial target image")
    if kernel_group.order * target.order != source_group.order:
        raise ValueError("specified kernel is not the full kernel")
    return {"source_order": source_group.order, "kernel_order": kernel_group.order,
            "target_order": target.order, "graph_order": graph.order,
            "target_degree": target_degree}
