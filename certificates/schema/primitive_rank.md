# Primitive groups and relative ranks: data format

[`primitive_rank.jsonl.gz`](../data/primitive_rank.jsonl.gz) contains the
finite data for Theorem S3.1, Lemma S3.3, Theorems S5.2, S6.7 and S9.9, and the
count of Section S14. Version 1 is a gzip-compressed sequence of JSON objects,
one per line: a header, the action records and a footer. The data are complete
relative to the classifications of transitive and primitive groups of small
degree ([LITERATURE.md](../../provenance/LITERATURE.md#classifications-of-small-groups)).

The [driver](../../computations/gap/primitive_rank.py) produces and checks the
data in separate runs, using only the repository and the pinned GAP packages.
The JSON is parsed as data, and only typed values are passed to GAP.

## Conventions and scope

Permutations are lists of images, with GAP's convention that permutations act
on the right. Lists of generator images follow the order of the source
`generators`. The trivial subgroup is given by the identity as generator.
Normal subgroups are subgroups of the given action; normal subgroups with
isomorphic quotients are separate records.

The data cover:

* the transitive groups of degrees 2–23, 25, 26, 28, 29, 31, 34 and 37 in
  TransGrp;
* the primitive groups of degrees 2–44 and 54 in PrimGrp.

The header fixes GAP 4.13.1, TransGrp 3.6.5 and PrimGrp 3.4.4. The fields
`catalogue`, `degree` and `index` of an action locate it in the library. The
checker builds the group from the given permutations, checks that it equals the
library's representative, and checks that the set of locators is exactly the
required set, not only that it has the right size. That these representatives
cover all conjugacy classes is the content of the published classifications;
the checker does not prove it.

A primitive group may also appear as a transitive group used by another
result. Such overlaps do not create additional cases or terms in a sum.

## Actions and normal subgroups

Each action has its generators and order. A transitive action also records the
relative 2-rank $h_{2,G}(G)$. Its field `normal_scope` is `all` in degrees 6,
9, 12 and 18, `transitive` in degrees 2, 4 and 8 (only the transitive normal
subgroups are listed), and `none` otherwise. A primitive action has `all` up to
degree 33 and `none` above.

Each normal-subgroup record gives generators, order, a prime $p$ and the
relative $p$-rank $h_{p,G}(N)=\dim N/N^p[N,G]$. The producer computes this from
the abelian invariants of $N/[N,G]$; the checker instead constructs
$[N,G]N^p$ from commutators and $p$-th powers of generators, checks that it is
normal and that the quotient is elementary abelian, and computes its dimension.
It compares the list of normal subgroups with a new computation of GAP's
`NormalSubgroups`, and rejects omitted, repeated, non-normal or changed
records. So the completeness of these lists relies on GAP's algorithm for normal
subgroups, unlike the data for 2-groups, whose lists are checked by closure.

A composition series is given as a chain of subgroups. The checker requires the
end points $G$ and $1$, that each term is normal in the next, that each quotient
is simple and nontrivial, and that the orders of the quotients multiply to
$|G|$. The number of factors of order three is counted from the series; it is
not the exponent of 3 in $|G|$.

## Further witnesses

* **Lemma S14.3.** The eleven actions of degree 6 or 12 identified in this
  lemma carry witnesses for the structure used there: a normal Sylow
  3-subgroup of index two; a normal 2-subgroup that is a cyclic
  $\mathbb F_2[C_3]$-module, with an explicit vector whose orbit under a
  complement generates it; a normal 3-subgroup with orbits of size three (a
  prime base), with the blocks and the map to the action on them; or the
  translations $V_4^3$ of three blocks of size four, with a complement and its
  action on the nine nonzero translations. The last case applies only to
  subgroups with exactly one orbit with action $C_3$ and no orbit with the
  natural action of $A_4$. The witnesses are sufficient conditions; the data do
  not claim that they pick the first applicable case.
* **Theorem S9.9.** Each of the 91 nonsoluble transitive groups of degree 18
  has a permutation of order three moving all eighteen points; membership and
  the absence of fixed points are checked.
* **Theorem S5.2.** The primitive groups of degrees 5–29 with nonabelian socle
  record the socle. If the socle $S$ is simple, a map with kernel $S$ onto the
  regular action of $G/S$ shows $2|G:S|\le\deg G$. The four groups whose socle is
  not simple are treated by the argument for $a\ge2$ in the paper.
* **Theorem S6.7.** For the nonsoluble affine groups of degrees 8, 16 and 27
  the data record the translation subgroup, a point stabilizer and its
  composition series. The checker verifies the bounds for the abelian
  composition factors and the margin, using $\log_2(3)/3<17/32$. The bound for
  cocycles and the counting argument are proved in the paper.

## What is checked

The inequalities checked are: the bound of Theorem S3.1, with exactly the four
critical actions as exceptions; the bounds $\delta_R(N)<3r/20$ and
$a_3(R)<3r/10$ of Lemma S3.3, with their exceptions; the equalities in degree
9 and their absence in degree 18; the stability bound for relative 3-ranks in
the degrees listed; that every subgroup in Section S14 with a large relative
rank is covered by a witness of Lemma S14.3; and the bound for the nonsoluble
groups of degree 18.

The data also contain four primitive groups of degree 54 with composition
series, for which the checker verifies the conditions on composition factors
used in an argument through minimal block systems. The data do not list the
transitive groups of degree 54 or 162, and contain no normal subgroups of the
primitive groups of degree 54.

A complete check ends with `PASS PRIMITIVE RANK VERIFY`. It rejects wrong
counts, missing locators and malformed series or maps. A successful check
establishes these finite statements relative to the classifications and to
GAP. It is not a Lean proof, and it does not prove the main theorem.
