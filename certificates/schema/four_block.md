# Four blocks of size two, with action $A_4$ or $S_4$ on the blocks

[`four_block.json.gz`](../data/four_block.json.gz) contains the data for
Proposition S12.8: the ten transitive actions on eight points with four blocks
of size two on which they act as $A_4$ or $S_4$, all their 72 normal subgroups,
their normalizers in $S_8$, the kernels and degrees of their irreducible
characters, and five quotient maps. Permutations are lists of images; the
images of a map are listed in the order of the source generators. Normal
subgroups with isomorphic quotients are separate records.

## Completeness of the actions

The [checker](../../computations/gap/four_block.g) constructs the list itself.
It generates the 67 subspaces of the kernel $C_2^4$ by adjoining vectors. For
each of the two actions of the top ($A_4$ and $S_4$) the only invariant
subspaces are zero, the constant line $C$, the augmentation subspace and the
whole space. For each of these it tries every pair of corrections in $C_2^4$ to
two fixed generators of the top. Every subgroup that maps onto the top contains
lifts of these generators, and with its kernel they generate it, so this finds
every action. Conjugation by the kernel reduces the lists, and conjugacy in
$S_8$ shows that the ten transitive representatives are distinct. The checker
matches each action in the data with a constructed one and checks its
normalizer.

## Completeness of the normal subgroups

Every normal subgroup is constructed as an intersection of kernels of
irreducible characters. This gives all of them: the regular representation of
$U/N$ is a sum of irreducible representations, whose kernels, inflated to $U$,
intersect in $N$. The checker compares the whole lattice of normal subgroups and
all pairs (kernel, degree) of irreducible characters with the data. It uses
GAP's character and group algorithms, but no group library and not
`NormalSubgroups`.

## The quotient maps

For the five actions whose kernel on the blocks has order at least eight, the
checker verifies that the constant subgroup $C\cong C_2$ is central, that every
nontrivial normal subgroup contains it, and that the action has a faithful
irreducible character. Each of the five maps is onto a quotient by $C$, with
kernel exactly $C$, and the number of normal subgroups containing $C$ is
checked. The four target groups keep the same action of $C_3$ on both factors
$V_4$, and where needed the exchange of the factors or a simultaneous
involution. The target with two copies of the same module over $\mathbb F_4$
has five distinct kernels of maps onto $A_4$ and no faithful irreducible
character; both facts are checked.

These are the finite inputs to the counting lemmas for characters and repeated
modules in Proposition S12.8; the bounds over all complements, the rank bounds
and the sums are proved in the paper. The data say nothing about other actions
on the blocks.

## Commands

```sh
python3 computations/gap/run_four_block.py verify
python3 computations/gap/run_four_block.py export --output /tmp/four-block-candidate.json.gz
python3 computations/gap/run_four_block.py verify --input /tmp/four-block-candidate.json.gz
```

The options `--gap-command` and `--timeout` come before the subcommand.
Producing and checking are separate steps. All paths are inside the repository;
the data are parsed as JSON, and errors or a missing final verdict reject the
run.
