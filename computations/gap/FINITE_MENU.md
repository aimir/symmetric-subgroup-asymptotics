# Transitive 2-groups of degree at most 16

These programs produce and check the data for Lemma S19.7: every transitive
2-group of degree 2, 4, 8 or 16 outside the 17 actions of the list
$\mathcal A$, every normal subgroup of it, and a certificate for each pair.
Normal subgroups with isomorphic quotients are separate records.

The [format and the completeness argument](../../certificates/schema/binary_menu.md)
are described separately. The data are in
[`binary_menu.jsonl.gz`](../../certificates/data/binary_menu.jsonl.gz), and the
17 actions of $\mathcal A$ in
[`base_alphabet.json`](../../certificates/data/base_alphabet.json).

## Checking

From the repository root, with Python 3.9 or later and GAP:

```sh
python3 computations/gap/finite_menu.py verify
```

The command finds `gap` or `sage --gap` on the search path. A command and a
timeout can be given before the mode:

```sh
python3 computations/gap/finite_menu.py --gap-command 'sage --gap' --timeout 7200 verify
```

The checker builds the groups and maps from the permutations and verifies:

* every transitive subgroup of index two of every action, starting from the
  Sylow 2-subgroup of each degree, with conjugating permutations;
* every central extension of order two of every listed normal subgroup,
  starting from the trivial subgroup;
* the normalizer of each action in the symmetric group, and that the actions of
  $\mathcal A$ are the fixed ones;
* every certificate (blocks of size two with a subspace, a faithful
  representation of smaller degree, a bound for the centre, or a map from a
  subdirect product);
* all counts, that every action is reached, and the framing of the input.

The checker uses neither a library of transitive groups nor `NormalSubgroups`;
the producer uses both to find the data. GAP's algorithms for permutation
groups, quotients, centres and homomorphisms are trusted. This is not a Lean
proof.

The data contain:

| Records | Number |
|---|---:|
| Actions | 1,457 |
| In $\mathcal A$ / other regular / other not regular | 17 / 19 / 1,421 |
| Normal subgroups of actions outside $\mathcal A$ | 132,009 |
| Certificates of type `pair` / `character` / `transport` | 131,975 / 30 / 4 |
| Transitive subgroups of index two | 10,298 |
| Central extensions of order two | 450,951 |

No record needs the type `direct`, which is tested separately. The 132,009
normal subgroups comprise 272 of the regular actions and 131,737 of the others.
The number of actions is not claimed to be the number of conjugacy classes. The
[manifest](../../certificates/manifests/finite_witnesses.json) records the
checksums of the data and of the checker; a checksum is not a result.

## Producing new data

The producer takes its representatives from GAP 4.13.1 with TransGrp 3.6.5. It
also uses the SmallGrp library to reuse faithful representations of small
quotients; each reuse is recorded with an explicit isomorphism. The checker
does not require the representations to have minimal degree.

```sh
python3 computations/gap/finite_menu.py export --output candidate_menu.jsonl.gz
python3 computations/gap/finite_menu.py verify --input candidate_menu.jsonl.gz
```

The producer writes to a temporary file and renames it only after its final
check; an existing output needs `--force`. Groups, normal subgroups,
representations and generators may come in a different order with another
version of GAP, so the output need not be identical to the committed file; the
checker verifies the mathematical properties.

A smaller run of the same programs:

```sh
python3 computations/gap/finite_menu.py export --widths 2 4 8 --output small_menu.jsonl.gz
python3 computations/gap/finite_menu.py verify --input small_menu.jsonl.gz --allow-partial
```

A partial check reports the degrees it covers. Without `--allow-partial` the
checker requires all four degrees, and a small run is not the complete check.

A separate command produces a candidate list of the 17 actions of
$\mathcal A$ with their normalizers:

```sh
python3 computations/gap/finite_menu.py export-alphabet --output candidate_alphabet.json
```

The committed list defines $\mathcal A$. Another set of actions with the same
orders and weights may not be substituted: the checker requires every action
in the header to be conjugate, with the same role, to one in the committed
list.

## Controls

```sh
python3 computations/gap/finite_menu.py controls
```

This checks the certificates of 729 normal subgroups, the four maps of case
(iv) under relabellings of the points, and an example of the type `direct`. It
uses `NormalSubgroups` to generate the test cases; the complete check does not.

Errors, syntax warnings, a nonzero exit status, missing `PASS` lines and
truncated or malformed data all cause failure. The wrapper passes quoted
arguments directly to the program and never runs the contents of the data as a
command.

## Scope

Each of the four kinds of certificate leads to an estimate through a theorem of
the paper. The computation checks the hypotheses about groups, modules and maps,
and the completeness of the lists; it does not derive a bound for lifts of
homomorphisms from a numerical inequality, or the weighted asymptotic estimate
from the reconstruction. The weights, the treatment of the critical actions and
the attachment are part of the paper's argument.
