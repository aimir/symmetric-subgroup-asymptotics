# Transitive 2-groups of degree at most 16: data format

The file [`binary_menu.jsonl.gz`](../data/binary_menu.jsonl.gz) contains the
data for Lemma S19.7: every transitive 2-group of degree 2, 4, 8 or 16 that is
not in the list $\mathcal A$ of Section 8, every normal subgroup of it, and a
certificate for each pair. Version 1 is a gzip-compressed sequence of JSON
objects, one per line: a header, one record for each action, and a footer. The
file is data, not GAP code; the Python wrapper checks the JSON types and passes
the values to GAP as quoted literals, without a shell.

The [producer and checker](../../computations/gap/finite_menu.py) use the
[certificate checks](../../computations/gap/finite_entry_witnesses.g) and the
[closure checks](../../computations/gap/finite_menu_coverage.g).

## Conventions

A permutation of degree $w$ is the list of the images of $1,\dots,w$. GAP
composes permutations from left to right, so $i^{gh}=(i^g)^h$, and
$H^c=c^{-1}Hc$. A list of generator images has one entry for each generator of
the source group, in the order given. The trivial action has degree zero and an
empty list.

Subgroups are given by generators in the permutation action of the group
containing them. Normal subgroups with isomorphic quotients are separate
records. Quotient groups and their faithful representations are given by
explicit homomorphisms, whose kernels are checked; an identifier of an
abstract group is never used to accept a certificate.

## Header

* `kind="header"`, `schema_version=1`, and `widths`, the degrees covered. A
  complete check requires `[2,4,8,16]`; a check of fewer degrees needs a
  separate command-line flag and reports its scope.
* `nodes` gives, for each action, a unique string `id`, its `degree`, its
  generators (`generators`, in order) and its `order`. The fields
  `normalizer_generators` and `normalizer_order` give its normalizer in the
  symmetric group; the checker verifies that these generate the whole
  normalizer, not only a subgroup of it.
* `roots` gives one action of each degree and a permutation conjugating the
  iterated wreath product of $C_2$, constructed by the checker, to it.
* `base_alphabet` gives the 17 actions of $\mathcal A$, with their `role`
  (`critical`, `cyclic4` or `carrier`, the last meaning one of the twelve
  exceptional actions), orders and normalizers. Each must be conjugate, with
  the same role, to the corresponding action in
  [`base_alphabet.json`](../data/base_alphabet.json).
* `degree16_chart` and `degree8_charts` contain the data for the four pairs
  that need case (iv) of Lemma S19.7.
* `producer` records the versions of GAP and TransGrp used to find the data.
  The `catalogue_locator` fields are labels only; the checker never uses them to
  infer an action, a normal subgroup, a map or completeness.

The actions need not be pairwise nonconjugate: the closure argument below is
valid with repetitions. So the number of actions is not a count of conjugacy
classes.

## Action records and closure edges

Each action record has `kind="action"`, its `id` and a `role`.
`action_children` lists every transitive subgroup $H$ of index two in $U$, with
generators of $H$, the `id` of an action and a permutation conjugating $H$ to
it. The checker computes all subgroups of index two and confirms that the
omitted ones are intransitive.

If $U$ is regular the list is empty, since a proper subgroup of a group of
order $w$ cannot be transitive on $w$ points. An action of $\mathcal A$ that is
not regular still lists all its transitive subgroups of index two.

A record with role `base` also has `base_index` and `base_conjugator`, which
identify $U$ with an action of $\mathcal A$. Its `normals` list is empty, since
Lemma S19.7 concerns only actions outside $\mathcal A$.

Every other action has role `regular` or `nonregular` and a list `normals` of
all its normal subgroups. A normal-subgroup record contains
`normal_generators`, `normal_order`, `children` and one certificate.
`children` is the sorted list, without repetitions, of the indices in the same
list of all central extensions of $N$ of order two in $U$, that is, of the
preimages of the subgroups of order two of $Z(U/N)$.

## Certificates

| `kind` | Data and condition checked |
|---|---|
| `pair` | Case (i): a system of blocks of size two given as an ordered list `frame`; `top_images`; generators `kernel_generators` of the kernel $K$; `intersection_generators` of $M=K\cap N$; and `cut_lift_generators` of a subgroup $C_0$ with $M\le C_0\le K$. The checker verifies $[C_0,U]\le M$, computes all the dimensions and checks the map onto a faithful representation of $U/(KN)$. |
| `direct` | Case (ii): `cover_degree`, one row of `cover_images` for each generator of $U$, and `gap`. The map is onto its image, has kernel exactly $N$, moves exactly `cover_degree` points, and `gap` $=w-$`cover_degree` $>0$. |
| `character` | Case (iii): `quotient_order`, `z`, and `centre_lift_generators` and `omega_lift_generators` in the degree of $U$, whose images must be the whole centre of $U/N$ and all of its elements of order at most two. The checker verifies $38^{8z}<2^w25^{8z}$ in integers. |
| `transport` | Case (iv): `quotient_degree` and `quotient_generators`; `alpha_images`; `cover_generators` of $P$; `beta_images` and generators `cover_kernel_generators` of the kernel of $\beta$; and a `word` listing, for each orbit of $P$, its `block` and `base_index`. Both maps are onto the same quotient and $\ker\alpha=N$. Each orbit of $P$ projects onto its assigned action of $\mathcal A$, the degree is that of $U$, and at least a quarter of the points lie in noncritical orbits. |

For a `pair` certificate write $A=K/M$ and $C=C_0/M$. The numerical fields are

    dimA = log_2 |K/M|,
    t    = dim A^U,
    ell  = dim (A/A^U)^U,
    c    = dim C,
    r    = dim (A/C)^U,
    gap  = w - cover_degree - 2c - 4r > 0.

The subgroup $C_0$ is central in the same section $K/M$ of $U$, and the kernel
of the map to the cover is exactly $KN$. The checker computes the fixed points
by commutators in $U$ itself. Cached computations are keyed by the action, the
ordered system of blocks and the full element sets of $M$ and $C_0$; each normal
subgroup is still checked separately.

A `transport` certificate keeps the group $P$ generated by `cover_generators`.
For degree 16 it is a proper subgroup of $C_4\times D_8^3$ (orbits of length
four), and the whole product cannot be used instead. For degree 8, the regular
representation of degree 16 of the quotient serves only to write the maps as
permutations; its points are not points of $P$.

## Footer and rejection

The footer has `kind="footer"`, `schema_version=1`, and `counts` of the actions
(base, regular and not regular), the normal subgroups, both kinds of edges and
the four kinds of certificate. The checker recomputes every count, checks that
each action was processed exactly once, and checks that every action can be
reached from the root of its degree.

The checker rejects a missing record, a missing transitive subgroup of index
two, a missing normal subgroup or central extension, a wrong map, kernel or
dimension, a changed action of $\mathcal A$, and a missing final verdict. A
successful exit of GAP alone is not acceptance; errors and syntax warnings are
rejected.

## Why the two closure checks prove completeness

This is Lemma S19.5. For $w=2^a$ the iterated wreath product $W_w$ has order
$2^{w-1}$, the 2-part of $w!$, so it is a Sylow 2-subgroup of $S_w$, and every
2-subgroup of $S_w$ is conjugate into it. Every subgroup of a finite 2-group is
the bottom of a chain of subgroups each of index two in the next. If the bottom
subgroup is transitive, so is every group in the chain, so intransitive
subgroups can be omitted. Hence checking all transitive subgroups of index two
of every action that is not regular, with explicit conjugating permutations,
shows that every transitive 2-group of these degrees is in the list.

The checker finds the subgroups of index two through $U/\Phi(U)$: it verifies
that the chosen generators give a basis of this elementary abelian 2-group and
runs over all its nonzero linear forms, whose kernels are exactly the subgroups
of index two. The group libraries play no part.

For normal subgroups, let $N<L$ be normal in a finite 2-group $U$. The
nontrivial normal subgroup $L/N$ of $U/N$ meets $Z(U/N)$ nontrivially, by the
class equation, so it contains a central element of order two. Its preimage is a
normal subgroup containing $N$ with index two and contained in $L$. Repeating
this reaches $L$ from the trivial subgroup. The checker requires the trivial
subgroup and, for every listed normal subgroup, all its central extensions of
order two, so the list is complete. It computes the centre and its elements of
order two, and does not call `NormalSubgroups`.

These arguments are combined with a GAP computation: acceptance relies on
GAP's algorithms for permutation groups and quotients, on the Python parser and
on the checker code. It is not a Lean proof. The bounds for lifts, the weighted
sums and the asymptotic estimates are proved in the paper, not by this
computation.
