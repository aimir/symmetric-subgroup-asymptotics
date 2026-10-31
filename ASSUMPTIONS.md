# What is proved, computed and assumed

This page states what the proof of the main theorem assumes, what the Lean
proof establishes, and what the computer checks do and do not show. The
statements are in [SPEC.md](SPEC.md), and the published results used are
listed in [provenance/LITERATURE.md](provenance/LITERATURE.md).

## Mathematical assumptions

The proof uses standard results of finite group theory, linear algebra,
representation theory, group cohomology and analysis, together with the
published results listed in LITERATURE.md. Some of these depend on the
classification of finite simple groups, for instance the bounds for subgroup
indices and outer automorphism groups of simple groups, the theorem of
Aschbacher and Guralnick, and the classifications of primitive groups of
small degree. The proof therefore depends on the classification.

The results proved for this proof, such as the section bounds, the transfer
theorems, the joint count of Section S20, the reconstruction of a subgroup
from its quotients (Section S19) and the sum over all transitive actions, are
proved in the paper and its supplement. They are not assumptions.

Each published bound is applied only under its own hypotheses: to the group
acting, with its faithful degree, its normal subgroups and its field. In
particular a quotient group does not inherit the degree of a faithful
permutation action of the group. LITERATURE.md distinguishes journal articles
from preprints and records when a statement is quoted through another paper.

## The Lean proof

The Lean project proves T1, T2 and T3 of SPEC.md, taking seven published
results as explicit hypotheses:

1. the theorem of Aschbacher and Guralnick that every finite group is generated
   by a soluble subgroup and one more element;
2. the bound $\lfloor s/2\rfloor$ for the number of generators of a subgroup of
   $S_s$ other than $S_3$ (McIver and Neumann);
3. Tracey's bound $\lceil w/\sqrt{\log w}\rceil$ for the number of generators
   of a transitive group of degree $w$;
4. Tracey's description of the transitive groups of degree $3\cdot2^m$ without
   a soluble transitive subgroup;
5. the bound $2^{o(n^2)}$ for the number of transitive subgroups of $S_n$
   (Lucchini, Menegazzo and Morigi);
6. the bound $5^{(b-1)/3}$ for the number of conjugacy classes of a subgroup of
   $S_b$ (Garonzi and Maróti);
7. the bounds $\ell^2<|S|$ and $|\mathrm{Out}(S)|\le3\log\ell$ for a nonabelian
   simple group $S$ with least proper subgroup index $\ell$
   (Ballester-Bolinches, Esteban-Romero and Jiménez-Seral).

[formal/README.md](formal/README.md#hypotheses-of-the-final-theorem) gives
their exact Lean statements. The other published results that the paper uses
are proved in Lean or avoided; in particular the bound
$s_n\le2^{n^2/16+O(n^{3/2})}$ of Roney-Dougal and Tracey is proved from the
first hypothesis. No classification of primitive or transitive groups is a
hypothesis: where the paper checks a list of groups from a classification,
the Lean proof proves that the list is complete or uses another argument. Apart
from the seven hypotheses, the final theorems use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

### What the formal result covers

A formal result about the main theorem is one of three kinds.

* **A conditional result:** the final implication is proved, but some results
  specific to this project are hypotheses. This proves the implication, not the
  theorem.
* **A proof relative to published results:** every argument specific to this
  project, including the finite computations, is proved in Lean, and each
  remaining published result is a named hypothesis with its full statement and
  source.
* **A complete proof:** the published results are proved as well, and only
  the standard axioms remain.

The current result is of the second kind. The rules for it are:

* No bound specific to this project, and no statement that a list of actions,
  normal subgroups, characters or modules is complete, may be a hypothesis.
  These must be proved.
* A published classification may be a hypothesis, but the correspondence
  between the classification and the lists used in the proof must be proved.
  (The current final theorems use no classification at all.)
* Each hypothesis must appear in the statement of the final theorem, not be
  declared as an axiom. An axiom report does not show a theorem passed as an
  argument, so the review must read the statements as well as the axioms.
* Proof placeholders, unproved lemmas and hidden assumptions that some data are
  accepted by a checker are not allowed.

The recorded verification is a snapshot. On 22 October 2026, at commit
`3185df86`, every module then imported by the public root was checked against
its source and the record of a successful check; the final theorems then had
eight hypotheses. The axiom audit was repeated for the seven-input theorems
when they were exported later that day (commit `cfe60326`). The source has
changed since, and a later revision is verified only by running the checks
again; counting its imports establishes nothing further. The verification
does not cover optional modules outside the checked set, or the
correspondence between the compiled files of Lean and mathlib and their
sources. Logs, check records and status notes are kept outside this
repository.

Checking the sources, rerunning the computations, reviewing the manuscript
and checking the Lean proof are separate activities, and are reported
separately.

### Older interfaces

Some older Lean theorems take as hypotheses statements that are not published
results, such as `PublishedDegreeTwoFourPairClassification` (a list of
certificates for four blocks of size two) and `RDTMarkedC4ReductionInput`.
These are now proved:
[`FourPairCanonicalClassification.classification`](formal/SymmetricSubgroupAsymptotics/FourPairCanonicalClassification.lean)
builds the certificates for four blocks of size two, and the moment bound of
Section S14 is constructed in Lean
([`ActualGlobalMarkedMoment.marked_bound`](formal/SymmetricSubgroupAsymptotics/MarkedC4ActualGlobalMarkedMoment.lean)).
Neither is a hypothesis of the final theorems.

An older list of the actions with sixteen blocks of size two was incomplete:
it omitted the imprimitive actions on the sixteen blocks that have no blocks
of size two and whose action on a block has order divisible by three, such as
$A_4\wr C_4$. The current proof uses a minimal block system of the action on
the blocks and treats all four cases (primitive, eight blocks of size two,
four blocks of size four, two primitive blocks of size eight); the primitive
case uses the translation subgroup, so no list of primitive groups of degree
16 is needed. The same argument removes the need for the list of transitive
groups of degree 12. The case of six blocks of size two is proved uniformly,
and the case of eight blocks of size two follows from the classification of
transitive groups of degree eight, which is proved in Lean; the alternative
table with 527 entries is not needed.

### The classification of finite simple groups in Lean

Another part of the Lean project, which the final theorems do not need,
works towards proving the hypotheses from an explicit statement of the
classification. Its current theorem replaces the first, second, fifth and
seventh hypotheses by the classification and two hypotheses about sporadic
groups: a condition on Sylow subgroups for 12 of them, and a weaker form of
the seventh hypothesis for the 21 that are not Mathieu groups. The third, fourth and sixth
hypotheses remain. So it is not a proof from the classification alone. Its
status is summarized in
[formal/README.md](formal/README.md#optional-work-on-the-classification-of-finite-simple-groups).

## Finite computations

A computer check of a finite list of groups involves three separate claims:

1. **soundness:** if the checker accepts the recorded permutations, maps and
   inequalities, then the stated property holds for each recorded group;
2. **completeness:** every action and normal subgroup that the theorem
   quantifies over appears in the list, up to conjugacy in the symmetric
   group, and the property is preserved under that conjugacy;
3. **evaluation:** the checker accepts the recorded data.

The GAP and Python checks in this repository give evidence of the third
claim for the recorded data. A message `PASS`, a checksum or a set of correct
examples does not prove completeness or a Lean theorem. The completeness of a
classification of actions also does not imply that a list of their normal
subgroups is complete.

Completeness is established as follows.

* **Transitive 2-groups of degree at most 16.** The checker for the
  [list of 2-groups](certificates/schema/binary_menu.md) verifies that the list
  contains a Sylow 2-subgroup of each symmetric group and is closed under
  taking transitive subgroups of index two, and that the list of normal
  subgroups contains the trivial subgroup and is closed under central
  extensions of order two. The schema proves that these two closure properties
  imply completeness. The checker uses explicit permutations and GAP's
  algorithms, but neither the classification library nor GAP's function
  `NormalSubgroups`. It records the normalizer of each action in the symmetric
  group and checks it against GAP's normalizer algorithm. A separately pinned
  list of base actions fixes the actions used, so that they cannot be replaced
  by other actions with the same numerical bounds.
* **Other lists.** The [certificate inventory](certificates/README.md) states
  the evidence for each. The lists of normal subgroups of actions that are not
  2-groups are built from normal closures of conjugacy classes; those for the
  actions on blocks of size two and four, from intersections of kernels of
  irreducible characters. The checker for primitive groups and relative ranks,
  and the construction for blocks of size nine, use GAP's `NormalSubgroups`
  for small groups. Lists generated from block structure and lists taken from
  a classification are kept apart. Character tables, conjugacy, presentations
  and normalizers are computed by GAP.
* **Normalizers.** A recorded set of generators of a normalizer proves only a
  lower bound for its order, unless completeness is shown separately. The
  weight of an action is the order of its normalizer in the symmetric group,
  not the order of an abstract automorphism group.
* **The four exceptional pairs of Lemma S18.7(iv).** The data record maps
  $\alpha\colon U\to Q$ and $\beta\colon P\to Q$ onto the same quotient, with
  their kernels and the degree of $U$. For degree 16, the image $P$ is a proper
  subgroup of $C_4\times D_8^3$; replacing it by the whole product changes the
  relations between the factors. The reconstruction keeps all the correlated
  coordinates, and its weighted estimate is a general argument, not a finite
  check.

The certificate documentation and the
[documentation of the computations](computations/README.md) state the scope of
each check. The computations are not part of the Lean proof. The Lean proof
contains its own versions of the finite checks, checked by the Lean kernel,
and replaces several of them by structural arguments; for example the bounds
of Section S13 for blocks of size four are proved without a list of actions.
The computed lists are evidence for the recorded data; they are not
hypotheses of the Lean theorems.
