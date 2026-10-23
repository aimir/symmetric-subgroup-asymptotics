# Eight or sixteen blocks of size four with no 3-part in the kernel

This package checks finite data for Lemma S13.3 (`lem:finite-zero-frames`).
It verifies the group actions and the kernels of the stabilizer maps directly,
rather than deducing the existence of the induced modules from group orders.
Apart from GAP's library of primitive groups, no file outside this directory is
read, and the Python programs use only the standard library.

The paper now needs less than these data (see
[certificates/README.md](../../certificates/README.md#other-finite-lists)); the
complete lists of submodules remain an independent check of the bound for
eight blocks.

Run all checks from any directory:

```sh
python3 /path/to/symmetric-subgroup-asymptotics/computations/frames/run_frames.py --gap-command '/path/to/sage --gap'
```

GAP on the search path is also found. The four parts that can be selected are
`all`, `modules8`, `groups8` and `groups16`. The wrapper rejects errors,
warnings, missing completion messages, timeouts and nonzero exit statuses. The
arithmetic checker does not use Python's `assert`, which can be disabled.

## Scope

* **Eight blocks.** The checks use the 24 transitive tops of degree 8 that are
  not 2-groups: 17 constructed imprimitive actions and the seven primitive
  ones. Every normal subgroup of a top enters the computation of its relative
  2-rank. Every kernel of a stabilizer map with quotient $C_3$ or $S_3$ is kept,
  giving 30 induced modules on 20 tops. The bound $z_2^*(T)\le2$ is checked for
  **all 24** tops, including the four without an induced module.
* **The modules.** The 30 modules over $\mathbb F_2$ have dimension 16. Their
  812 submodules are checked independently: every orbit of vectors is listed,
  every cyclic submodule formed, and the list is checked to be closed under sums
  with cyclic submodules, which proves it complete. There are 21,892 orbits of
  vectors and 39,449 sums. Every module needs at most two generators.
* **Sixteen blocks, imprimitive tops.** Each of the 29 constructed tops of
  degree 16 has one suitable stabilizer kernel. Each record gives a Sylow
  3-subgroup and an element of its normalizer of 2-power order; the dimension of
  the space fixed by both, plus the relative rank of the top, is at most ten.
* **Sixteen blocks, primitive tops.** All 22 primitive groups of degree 16 are
  checked, including those with no suitable kernel. Their nine induced modules,
  on seven tops, have subgroups of odd order as witnesses and satisfy the same
  bound ten.
* **Primitive actions of degree eight on a block.** The lists of normal
  subgroups and the orbit lengths of the Sylow 3-subgroups of the seven primitive
  groups of degree eight are checked separately; they are used in the Goursat
  argument for two blocks.

These checks do not list the affine extensions of degree 32 or 64. The paper's
arguments handle every translation kernel, proper or trivial, and every
nonsplit extension, and give the bounds for nontrivial socles that are needed
besides the central part checked here.

## Classifications used

The primitive groups are those of degrees 8 and 16 in PrimGrp, whose
completeness is the published classification. The data were produced with GAP
4.13.1 and PrimGrp 3.4.4. The scripts check the numbers of groups, their orders,
the local maps and the relative ranks; they do not prove the classification.
See the [PrimGrp documentation](https://gap-packages.github.io/primgrp/doc/chap1.html)
and [LITERATURE.md](../../provenance/LITERATURE.md#classifications-of-small-groups).

The 17 imprimitive tops of degree 8 come from the constructions for two blocks
of size four (Goursat graphs and exchanges) and for four blocks of size two
(lifts); these have exactly three actions in common. The paper proves that
these constructions are complete.

`construct_tops16.g` checks the completeness of the 29 imprimitive tops of
degree 16. It first shows that the eleven classes of subgroups of $S_4$ are
complete, by closure under adjoining every element. It then checks every
stabilizer map, both induced modules, every invariant kernel by cyclic
extension, and every class of complements by counting cocycles. Nonsplit
extensions are included.

## Data and how they are tied to the actions

`frames8.json` contains the matrices of the generators and the bases of all
submodules. `bindings8.g` gives the tops, the maps from point stabilizers, coset
representatives, the generators of the induced permutation action and a basis
over $\mathbb F_2$ that ties each matrix to its action. `groups8` reconstructs each
induced module and checks every matrix entry by conjugation; `modules8` then
proves the list of submodules complete by linear algebra over $\mathbb F_2$.

`tops16.g` gives the 29 imprimitive tops of degree 16. `frames16.g` contains the
38 stabilizer kernels, their **subgroups of odd order**, the normalizer elements
where used, and the numerical rows. `groups16` reconstructs each induced module,
recomputes the relative ranks of the tops, checks that all stabilizer kernels
are listed, and verifies each witness given; it does not search for a better
witness.

The encodings are described in [SCHEMA.md](SCHEMA.md).

## Producing the data

From this directory, the two producers are

```sh
gap -q -T produce_frames8.g
gap -q -T produce_frames16.g
```

They overwrite their data files; the checker never changes data. To rebuild the
29 tops of degree 16, run `gap -q -T construct_tops16.g`, which writes
`tops16_generated.g` and leaves the committed file unchanged. The
representatives it produces may differ from the committed ones within their
conjugacy classes.

The [manifest](../../certificates/manifests/finite_witnesses.json) records the
checksums of the data and programs. A checksum identifies the bytes; the
algorithms and the completeness arguments establish what is claimed.
