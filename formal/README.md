# Erdős problem 1162 in Lean 4.35.0

`SymmetricSubgroupAsymptotics.erdos_1162` in `SymmetricSubgroupAsymptotics/Erdos1162Unconditional.lean`
proves Erdős problem 1162, in the statement of formal-conjectures, without hypotheses: the number of
subgroups of the symmetric group of degree `n` is asymptotic to `Erdos1162.erdos_1162.answer`.

The proof is one application. Our theorem `erdos_1162_of_cfsg_alone`
(`SymmetricSubgroupAsymptotics/Erdos1162AxiomCFSGAlone.lean`) proves the statement from the
classification of finite simple groups, stated as `TauCeti.ClassificationStatement`, and AxiomMath's
`CFSGComparator.classification` (`Comparator/Solution.lean` in AxiomMath/CFSG) proves that statement.

## Versions

- Lean `leanprover/lean4:v4.35.0`.
- AxiomMath/CFSG at commit `965a0775e82217494217503621b843e1b0e1e337`, unmodified, as a Lake
  dependency. It brings Mathlib `074063781836922cb02701cd12943c9f51731afa` and TauCeti
  `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`.

Code taken from other projects, including selected AxiomMath proofs, and its licenses are listed in
`SymmetricSubgroupAsymptotics/External/NOTICE`.

## What was compiled

1. Every module of ours and every AxiomMath, TauCeti and Mathlib module they import: 40,759 modules
   besides Mathlib, which came from Mathlib's cache. `erdos_1162_of_cfsg_alone` depends on the
   axioms `propext`, `Classical.choice` and `Quot.sound` only.
2. `Checks4350/Erdos1162UnconditionalChallenge.lean`, which is `Erdos1162Unconditional.lean` with
   `import Comparator.Challenge` in place of `import Comparator.Solution`. AxiomMath's
   `Comparator/Challenge.lean` states `CFSGComparator.classification` with the proof `sorry`, and
   AxiomMath's `comparator.json` names `Comparator/Solution.lean` as its proof, with the permitted
   axioms `propext`, `Quot.sound` and `Classical.choice`. The file compiled, and
   `Checks4350/Erdos1162UnconditionalChallengeAudit.lean` reports that `erdos_1162` depends on
   `propext`, `sorryAx`, `Classical.choice` and `Quot.sound`, with `sorryAx` from `Comparator.Challenge`.
3. `Erdos1162Unconditional.lean` itself was not compiled. Its import `Comparator.Solution` needs all of
   AxiomMath's proof, about 206,000 modules that ours does not import.

A Lean import fails if two loaded modules declare the same name. We checked the names of the final
file's closure:

- for all compiled modules, from their `.olean` files: 2,223 names occur in more than one module, and
  each is the same theorem in each module (equation lemmas and the like), which Lean merges;
- for the 206,000 AxiomMath modules that were not compiled, from their source: none of our 3,397
  declarations outside the namespace `SymmetricSubgroupAsymptotics` is declared there.
- `Checks4350/HNLyClashProbe.lean` compiled. It imports, together, AxiomMath's HN and Ly certificate
  modules and the files of ours that had copies of them (they now re-export AxiomMath's modules).

## Building

Some of AxiomMath's modules read data files by paths relative to the working directory, such as
`Certificates/Data/CFSGNative/Fi22Pinned/fi22-forms.txt`, and Lake runs Lean in the directory where
`lake build` is called. The links `CFSG` and `Certificates` in this folder point to the same
folders of the AxiomMath dependency in `.lake/packages/cfsg`, so these paths also resolve here. Run
`lake build` from this folder, `formal/`.

The largest modules need about 27 GiB of memory. AxiomMath's repository has two pairs of files whose
names differ only in letter case (`CFSG/Certificates/Kernel/BabyMonster/Max2/data/r4.bin` and
`R4.bin`, and `.../Fu/data/w.bin` and `W.bin`), so build it on a case-sensitive file system; macOS's
default is not.

```
lake build SymmetricSubgroupAsymptotics.Erdos1162AxiomCFSGAlone
lake build Checks4350.Erdos1162UnconditionalChallengeAudit
lake build SymmetricSubgroupAsymptotics.Erdos1162Unconditional   # all of AxiomMath's proof
```
