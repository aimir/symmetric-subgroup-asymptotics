# GAP checks

This directory contains the GAP programs that check the finite data of
Appendix A, with Python wrappers. Each package has its own instructions:

| Package | Instructions |
|---|---|
| Transitive 2-groups of degree at most 16 (Lemma S19.7) | [FINITE_MENU.md](FINITE_MENU.md) |
| The exceptional actions (Section S21) | [CARRIER_CHECKS.md](CARRIER_CHECKS.md) |
| Primitive groups and relative ranks | [PRIMITIVE_RANK.md](PRIMITIVE_RANK.md) |
| Actions on 12 or 16 blocks of size two | [pair_top_checks.md](pair_top_checks.md) |
| Four blocks of size two | [four_block.md](../../certificates/schema/four_block.md) |
| Invariants of the exceptional actions | [carrier_socket.md](../../certificates/schema/carrier_socket.md) |
| Not used by the paper: degree 16, six blocks of size two, two blocks of size nine | [NONBINARY_CHECKS.md](NONBINARY_CHECKS.md), [SIX_BLOCK.md](SIX_BLOCK.md), [AFFINE9_STRUCTURE.md](AFFINE9_STRUCTURE.md) |

The [computation index](../README.md) lists all commands. No file outside the
repository is read. None of these programs proves the weighted estimates of the
paper or is a formal proof.

The rest of this page describes the checks of the four maps of case (iv) of
Lemma S19.7 and a test of a moment count.

## Running the checks

From the repository root:

```sh
python3 computations/gap/run_local_checks.py
```

Python 3.9 or later is used only to read JSON, write the GAP input and run the
process. The runner uses `gap` from the search path, or `sage --gap` if that is
available; a command can be given explicitly, without a shell:

```sh
python3 computations/gap/run_local_checks.py --gap-command 'sage --gap'
```

Paths are resolved from the location of the runner, so it works from any
directory. `--degree16 FILE` and `--degree8 FILE` select other input files, and
`--timeout SECONDS` changes the default limit of 120 seconds. The runner rejects
errors, syntax warnings, a nonzero exit status of GAP and missing final `PASS`
lines; GAP sometimes exits successfully after an error in a script, so the exit
status alone is not enough.

The default run does not call `TransitiveGroup`, `TransitiveIdentification`,
`SmallGroup` or `IdGroup`: the groups are given by permutations and checked with
GAP's algorithms. GAP itself is still trusted.

To check in addition that the actions and quotients are the ones named by their
TransGrp and SmallGroup labels:

```sh
python3 computations/gap/run_local_checks.py --catalogue-locators
```

This checks the labels only; it does not show that any library or list is
complete, and the default run does not need it.

## What is checked

`verify_local_charts.g` reads `certificates/data/degree16_quotient.json` and
`certificates/data/degree8_quotient_charts.json`.

* **Degree 16.** The orders of $U$ and $P$, the transitivity of $U$, that the
  map is onto with kernel of order 4, that this is the only normal subgroup of
  order 4 with the required properties, the centre, Frattini subgroup, derived
  subgroup, exponent and class of $P$, and its four orbits with actions $C_4$,
  $D_8$, $D_8$, $D_8$. The image is the subgroup of order 256, not the product of
  order 2048. A subgroup of $P\times C_2$, on 34 points, is recovered from its
  image under the full preimage map.
* **Degree 8.** Three pairwise nonconjugate actions of order 32, their normal
  subgroups of order 2, and maps from each of them and from `8T27` (of order
  64) onto the same group of order 16; the kernel of the map from `8T27` has
  order 4. For each source, the 32 automorphisms of the quotient give 96
  subgroups with an additional factor, each recovered from its image.
* **Degrees.** Both maps keep the degree of $U$. For degree 16 a quarter of the
  points are in noncritical orbits; for degree 8 all of them are, since `8T27`
  is an exceptional action and so noncritical.

`verify_shared_source_moment.g` constructs the map $A_4\to C_3$ by
permutations, lists the subgroups of $C_3\times C_3\times J$ **before** choosing
graphs, and lifts through the two copies of $A_4$. For $J=C_3$ and $J=C_3^2$ the
records are

```text
[e_Q(J), ordered pairs of onto maps, pairs with full joint image Q^2,
 number of graphs over all subgroups of J]
[[2,4,0,4], [8,64,48,80]].
```

So the proper joint images are included. The numbers 64 and 80 count different
sets; 80 includes graphs over proper subgroups of $C_3^2$. This is a test of the
count used for orbits with action $C_3$, not a proof of it or of Section S14. It
can also be run alone with
`gap -q -T computations/gap/verify_shared_source_moment.g`.

## Format of the data for degree 8 and the optional producer

Permutations are lists of images. The generators of `8T27` act on
$1,\dots,8$. Each map gives source and kernel generators on $1,\dots,8$,
quotient generators on $1,\dots,16$, one row of `alpha_images` for each source
generator, one row of `beta_images` for each generator of `8T27`, and
generators of the kernel of $\beta$. The regular representation of degree 16 of
the quotient only encodes it; it is not an action used in the count. The orders
of the quotients and kernels are verified, not read from the data, and library
labels are informational unless the optional mode checks them.

The committed data suffice. To produce new candidate data with GAP's library of
transitive groups:

```sh
gap -q -T computations/gap/export_degree8_charts.g > candidate_degree8.json
python3 computations/gap/run_local_checks.py --degree8 candidate_degree8.json
```

The producer depends on the library, and its choice of generators and maps may
vary between versions of GAP, so the output need not match the committed file.
Check new output before using it; never replace the committed file only because
the producer finished. The producer gives no evidence of completeness.

## Expected results

The checks were run with GAP 4.13.1 through Sage. The default run passes 454
assertions for the maps and 894 for the moment test; the optional label mode
passes 459 for the maps, with TransGrp 3.6.5, and the same 894. Four invalid
inputs are rejected: a malformed permutation, a map that is not onto, a wrong
kernel in degree 16, and a repeated action in degree 8.

The Python checker for degree 16 is independent of these GAP checks. The
[scope of the finite checks](../../docs/blueprint/FINITE_CERTIFICATES.md)
explains what they do not establish.
