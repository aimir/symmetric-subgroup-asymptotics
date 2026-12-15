# Erdős problem 1162 in Lean 4.35.0

`SymmetricSubgroupAsymptotics.erdos_1162` in `SymmetricSubgroupAsymptotics/Erdos1162Unconditional.lean`
proves Erdős problem 1162, in the statement of formal-conjectures, without hypotheses: the number of
subgroups of the symmetric group of degree `n` is asymptotic to `Erdos1162.erdos_1162.answer`.

The proof is one application. Our theorem `erdos_1162_of_cfsg_alone`
(`SymmetricSubgroupAsymptotics/Erdos1162.lean`) proves the statement from the classification of
finite simple groups, stated as `TauCeti.ClassificationStatement`, and AxiomMath's
`CFSGComparator.classification` (`Comparator/Solution.lean` in AxiomMath/CFSG) proves that statement.

## Versions

- Lean `leanprover/lean4:v4.35.0`.
- AxiomMath/CFSG at commit `965a0775e82217494217503621b843e1b0e1e337`, unmodified, as a Lake
  dependency. It brings Mathlib `074063781836922cb02701cd12943c9f51731afa` and TauCeti
  `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`.

Code taken from other projects, including selected AxiomMath proofs, and its licenses are listed in
`SymmetricSubgroupAsymptotics/External/NOTICE`.

## Layout

The library `SymmetricSubgroupAsymptotics` (root file `SymmetricSubgroupAsymptotics.lean`) holds the
proof from the classification. Its folder `SymmetricSubgroupAsymptotics/` contains:

| Path | Content |
|---|---|
| `Erdos1162Statement.lean` | The statement of formal-conjectures, copied, and its answer. |
| `Erdos1162.lean` | `erdos_1162_of_cfsg_alone`: the statement from the classification. |
| `Erdos1162Unconditional.lean` | `erdos_1162`: the statement without hypotheses. |
| `Statements.lean` | The targets T1, T2 and T3 of [`SPEC.md`](../SPEC.md). |
| `Counting/` | Exact counting, the critical model and its weights. |
| `Analysis/` | Coefficients, saddle-point estimates and the transfer to T2 and T3. |
| `Capacity/` | Capacity, fusion and character bounds over a common source. |
| `Binary/` | Binary actions; subfolders by construction (`Carrier/`, `Pair/`, `Four/`, `Plane/`, …). |
| `Nonbinary/` | Nonbinary transitive actions: `Non2/`, `Ternary/`, `SmallC/`. |
| `Pairs/` | Pair-top quotients. |
| `Markers/` | Marked and repeated-marker moments, and the bounded-core reductions. |
| `Primitive/` | Primitive actions: `Affine/`, `Socle/`, `Wreath/`. |
| `SimpleGroups/` | Finite simple groups by family: `Alternating/`, `Linear/`, `Unitary/`, `Symplectic/`, `Orthogonal/`, `Exceptional/`, `LieType/` (shared by the Lie families), `Sporadic/<group>/`, and `Bounds/`, the bounds the proof uses. |
| `Assembly/` | The sufficient conditions from the classification and their assembly into T1. |
| `GroupTheory/` | Finite group theory used throughout. |
| `Certificates/` | Generated finite certificates: action tables, kernels and bindings. |
| `External/` | Code from other projects, with `NOTICE`. |

The library `Checks` (folder `Checks/`) holds the axiom audits and the challenge file described below.
The links `CFSG` and `Certificates` in this folder point into the AxiomMath dependency (see
[Building](#building)).

## What was compiled

1. Every module of ours and every AxiomMath, TauCeti and Mathlib module they import: 34,021 modules
   besides Mathlib, which came from Mathlib's cache. Of these, 11,284 are ours, 21,788 AxiomMath's
   and 949 TauCeti's. `erdos_1162_of_cfsg_alone` depends on the
   axioms `propext`, `Classical.choice` and `Quot.sound` only (`Checks/Erdos1162Audit.lean`).
2. `Checks/Erdos1162UnconditionalChallenge.lean`, which is `Erdos1162Unconditional.lean` with
   `import Comparator.Challenge` in place of `import Comparator.Solution`. AxiomMath's
   `Comparator/Challenge.lean` states `CFSGComparator.classification` with the proof `sorry`, and
   AxiomMath's `comparator.json` names `Comparator/Solution.lean` as its proof, with the permitted
   axioms `propext`, `Quot.sound` and `Classical.choice`. The file compiled, and
   `Checks/Erdos1162UnconditionalChallengeAudit.lean` reports that `erdos_1162` depends on
   `propext`, `sorryAx`, `Classical.choice` and `Quot.sound`, with `sorryAx` from `Comparator.Challenge`.
3. `Erdos1162Unconditional.lean` itself was not compiled. Its import `Comparator.Solution` needs all of
   AxiomMath's proof, about 206,000 modules that ours does not import.

A Lean import fails if two loaded modules declare the same name, unless Lean can merge the two
declarations. It merges two theorems with the same statement, and a theorem with an axiom that has
its statement. We checked the names of the final file's closure against the modules that only
`Comparator.Solution` imports:

- the 9,034 of them that were compiled, mostly Mathlib, from their `.olean` files. Twelve names of
  ours are declared there too. All are equation or `congr_simp` lemmas that Lean generates, with the
  same statement on both sides, and Lean merges each of them (Lean 4.35's rule in `subsumesInfo`).
- the 206,225 AxiomMath and TauCeti modules that were not compiled, from their source. None of our
  3,493 declarations outside the namespace `SymmetricSubgroupAsymptotics` is declared there. A
  source check does not see names that a command generates, such as those of unnamed instances.

## Building

Some of AxiomMath's modules read data files by paths relative to the working directory, such as
`Certificates/Data/CFSGNative/Fi22Pinned/fi22-forms.txt`, and Lake runs Lean in the directory where
`lake build` is called. The links `CFSG` and `Certificates` in this folder point to the same
folders of the AxiomMath dependency in `.lake/packages/cfsg`, so these paths also resolve here. Run
`lake build` from this folder, `formal/`.

Of the modules we compiled, half needed less than 2.6 GiB of memory and 99% less than 7.3 GiB.
Eighteen needed more than 16 GiB, the largest 26 GiB (AxiomMath's
`Certificates.Kernel.Sporadic.ON.TrNetChk`). AxiomMath's repository has two pairs of files
whose names differ only in letter case (`CFSG/Certificates/Kernel/BabyMonster/Max2/data/r4.bin` and
`R4.bin`, and `.../Fu/data/w.bin` and `W.bin`), so build it on a case-sensitive file system; macOS's
default is not.

```
lake exe cache get
lake build SymmetricSubgroupAsymptotics Checks.Erdos1162Audit Checks.Erdos1162UnconditionalChallengeAudit
lake build SymmetricSubgroupAsymptotics.Erdos1162Unconditional   # all of AxiomMath's proof
```

`lake build` compiles many modules at once, and their memory adds up. On a machine with too little
memory for that, `../scripts/build_lean.py` compiles the same modules one or two at a time,
each with a memory limit, and keeps both under 40 GiB together:

```
python3 -B ../scripts/plan_lean.py . <logs>/graph.json
python3 -B ../scripts/build_lean.py <logs>/graph.json --log-dir <logs> --lake "$(elan which lake)"
```

`<logs>` must be outside the repository. A second run continues where the first stopped and
recompiles only modules whose sources, or whose imports, changed.
