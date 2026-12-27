# Erdős problem 1162 in Lean 4.35.0

`SymmetricSubgroupAsymptotics/Erdos1162Unconditional.lean` proves every main result of the paper
without hypotheses, as the following theorems of the namespace `SymmetricSubgroupAsymptotics`. Here
`s_n` is the number of subgroups of the symmetric group `S_n`, and `m = ⌊n/2⌋`.

The number of subgroups:

- `erdos_1162`: Erdős problem 1162, in the statement of formal-conjectures. The number `s_n` is
  asymptotic to `Erdos1162.erdos_1162.answer`.
- `allTargets`: the targets T1, T2 and T3 of [`SPEC.md`](../SPEC.md). T1 says that `s_n` is
  `(1 + O(2^{-cn})) · exactBenchmark n`.
- `noncriticalSubgroupCount_le`: all but an `O(2^{-cn})` fraction of the subgroups of `S_n` are
  critical.
- `logb_subgroupCount`: `log₂ s_n = n²/16 + (7/8) n log₂ n + O(n)`.

A uniform random subgroup `H` of `S_n`:

- `card_orbit_gt_eight_le`: all but an `O(2^{-cn})` fraction of the subgroups of `S_n` have all
  orbits of length at most 8.
- `card_no_orbit_eight_le`: all but an `O(2^{-cn})` fraction of the subgroups of `S_n` have an
  orbit of length 8.
- `card_not_isPGroup_two_le`: for even `n`, all but an `O(2^{-cn})` fraction of the subgroups of
  `S_n` are 2-groups.
- `card_not_isPGroup_two_or_nilpotent_le`: all but an `O(2^{-cn})` fraction of the subgroups of
  `S_n` are 2-groups or have a nilpotent normal subgroup of index 2.
- `card_not_isPGroup_two_or_inversionSemidirect_le`: all but an `O(2^{-cn})` fraction of the
  subgroups of `S_n` are 2-groups or semidirect products `A ⋊ P` of a normal subgroup `A` of order
  3 and a 2-group `P`, in which some element of `P` inverts `A`. Such a semidirect product is not
  nilpotent (`IsInversionSemidirect.not_isNilpotent`).
- `nilpotent_probability_odd`: for odd `n`, a subgroup of `S_n` is nilpotent with probability
  `6 (48n)^{-1/4} (1 + O(n^{-1/4}))`.
- `orderLogMean_even`, `orderLogMean_odd`: the mean of `log₂ |H|` is
  `3n/8 + √(n/12) - (48n)^{1/4}/8 + γ_n + O(n^{-1/4})`, where `γ_n = -2/3` for even `n` and
  `γ_n = log₂ 3 - 31/24` for odd `n`.
- `orderLogVariance`: the variance of `log₂ |H|` is `√(n/12) + O(n^{1/4})`.
- `orderLogLimitLaw`: `(log₂ |H| - E[log₂ |H|]) / (n/12)^{1/4}` converges in distribution to a
  standard normal variable.
- `orderMean`: the mean of `|H|` is `(1 + O(n^{-1/4}))` times
  `(θ_{1/2}/θ_0)^{(-1)^m} 2^{(3m+1)/4} exp((7/√2 - 4)√(m/6) + ((2^{-1/4} - 1)/2)(96m)^{1/4} - 17/24)`,
  and times `3·2^{-1/4}` if `n` is odd. Here `θ_z = ∑_{u ∈ ℤ} 2^{-(u+z)²}`.
- `orderVariance`: the variance of `|H|` is `(1 + O(n^{-1/4}))` times
  `2^{(3m+2)/2} exp((5/2)√(m/6) + ((2^{-1/2} - 1)/2)(96m)^{1/4} - 35/16)`, and times `9·2^{-1/2}`
  if `n` is odd.
- `orderVarianceLogRatio`: `ln(Var(|H|)/E[|H|]²) = (21/2 - 7√2)√(n/12) + O(n^{1/4})`, so the
  standard deviation of `|H|` is `exp(Θ(√n))` times its mean.
- `card_not_isCentralFrattiniTwoGroup_le`: for even `n`, all but an `O(2^{-cn})` fraction of the
  subgroups `H` of `S_n` are 2-groups of exponent 4 and nilpotency class 2 whose derived subgroup,
  Frattini subgroup and center are equal, with `|H| = 2^{d_2(H)} |Z(H)|`. Here `d_2(H)`
  (`binaryQuotientRank`) is the rank of the largest elementary abelian 2-group that is a quotient
  of `H`.
- `binaryQuotientRankMean_even`, `centerLogMean_even`: for even `n`, the mean of `d_2(H)` is
  `n/4 + O(2^{-cn})`, and the mean of `log₂ |Z(H)|` is
  `n/8 + √(n/12) - (48n)^{1/4}/8 - 2/3 + O(n^{-1/4})`.

The conjugacy classes of subgroups, and a subgroup `G` of `S_n` in a uniform random conjugacy
class:

- `subgroupConjClassCount_asymptotic`: the number `s̃_n` of conjugacy classes of subgroups of `S_n`
  is `(1 + O(2^{-cm})) g_m c̃_m` for `n = 2m` and `(1 + O(2^{-cm})) g_m (c̃_m + c̃_{m-1})` for
  `n = 2m + 1`. Here `g_m = binaryGaussianSum m`, and `c̃_m = classCoefficient m` is the
  coefficient of `x^m` in `exp(x + 7x²/6 + x⁴/12)`.
- `logb_subgroupConjClassCount`: `log₂ s̃_n = n²/16 - (1/8) n log₂ n + O(n)`.
  `logb_subgroupConjClassCount_ge` is its lower half, which follows from T3 alone.
- `noncriticalClassCount_le`, `classCount_orbit_gt_eight_le`, `classCount_no_orbit_eight_le`,
  `classCount_not_isPGroup_two_le`, `classCount_not_isPGroup_two_or_nilpotent_le`,
  `classCount_not_isPGroup_two_or_isInversionSemidirect_le`,
  `classCount_not_isCentralFrattiniTwoGroup_le`: the bounds above with conjugacy classes in place
  of subgroups. For example, all but an `O(2^{-cn})` fraction of the classes consist of critical
  subgroups.
- `nilpotent_classProbability_odd`: for odd `n`, `G` is nilpotent with probability
  `(3n/2)^{-1/4} (1 + O(n^{-1/4}))`.
- `classOrderLogMean_even`, `classOrderLogMean_odd`: the mean of `log₂ |G|` is
  `3n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 + γ̃_n + O(n^{-1/4})`, where `γ̃_n = -35/24` for even `n`
  and `γ̃_n = log₂ 3 - 25/12` for odd `n`.
- `classOrderLogVariance`: the variance of `log₂ |G|` is `(7/8)√(n/6) + O(n^{1/4})`.
- `classOrderLogLimitLaw`: `(log₂ |G| - E[log₂ |G|]) / (49n/384)^{1/4}` converges in distribution
  to a standard normal variable.
- `classOrderMean`: the mean of `|G|` is `(1 + O(n^{-1/4}))` times
  `(θ_{1/2}/θ_0)^{(-1)^m} 2^{(3m+1)/4} exp((13/(6√2) - 7/6)√(3m) + (2^{-1/4} - 1)(3m)^{1/4} - 71/48)`,
  and times `3·2^{-1/4}` if `n` is odd.
- `classOrderVariance`: the variance of `|G|` is `(1 + O(n^{-1/4}))` times
  `2^{(3m+2)/2} exp((11/12)√(3m) + (2^{-1/2} - 1)(3m)^{1/4} - 143/32)`, and times `9·2^{-1/2}` if
  `n` is odd.
- `classOrderVarianceLogRatio`: `ln(Var(|G|)/E[|G|]²) = (39√2/4 - 13)√(n/12) + O(n^{1/4})`.
- `classBinaryQuotientRankMean_even`, `classCenterLogMean_even`: for even `n`, the mean of
  `d_2(G)` is `n/4 + O(2^{-cn})`, and the mean of `log₂ |Z(G)|` is
  `n/8 + (5/4)√(n/6) - (3n/2)^{1/4}/4 - 35/24 + O(n^{-1/4})`.

They depend on the axioms `propext`, `Classical.choice`, and `Quot.sound` only. The count of
critical subgroups, `criticalSubgroupCount_relative_error` in
`SymmetricSubgroupAsymptotics/GroupTheory/AlmostAllSubgroupsCritical.lean`, needs no hypothesis at
all. Nor does the structure of the critical subgroups, in
`SymmetricSubgroupAsymptotics/GroupTheory/CriticalSubgroupStructure.lean`: all their orbits have
length at most 8 (`IsCriticalSubgroup.orbit_ncard_le_eight`), they are 2-groups when `n` is even
(`IsCriticalSubgroup.isPGroup_two`), and they are 2-groups or have a nilpotent normal subgroup of
index 2 when `n` is odd (`IsCriticalSubgroup.isPGroup_two_or_nilpotent`). They are also 2-groups or
semidirect products `A ⋊ P` as above (`IsCriticalSubgroup.isPGroup_two_or_isInversionSemidirect`, in
`SymmetricSubgroupAsymptotics/GroupTheory/OddCriticalStructure.lean`). The constant `θ_{1/2}/θ_0`
of `orderMean` and `classOrderMean` is within `3·10⁻⁶` of 1, also without hypotheses
(`OrderMoments.abs_theta_ratio_sub_one_lt`, in
`SymmetricSubgroupAsymptotics/OrderMoments/ThetaRatio.lean`).

The proof has two parts. Our theorem `T1_of_cfsg` (`SymmetricSubgroupAsymptotics/Erdos1162.lean`)
proves T1 from the classification of finite simple groups, as TauCeti states it
(`TauCeti.ClassificationStatement`), and the same file derives the consequences of T1. The
classification also gives two weighted forms of T1, with the same inputs
(`nonempty_preE7Inputs_of_cfsg`). In the first, each subgroup `H` of `S_n` counts `|H|^s` times
(`orderMoment_asymptotic_of_cfsg`, in `OrderMoments/`), and it gives the mean and the variance of
`|H|`. In the second, `H` counts `|N(H)| |H|^s / n!` times, where `N(H)` is its normalizer in
`S_n` (`classMoment_asymptotic_of_cfsg`, in `ConjugacyClasses/`). For `s = 0` this sum is the number
of conjugacy classes, and the second form gives the theorems on conjugacy classes.
AxiomMath's `CFSGComparator.classification` (`Comparator/Solution.lean` in AxiomMath/CFSG) proves
the classification in this form, and `Erdos1162Unconditional.lean` applies our theorems to it.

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
| `Erdos1162.lean` | `T1_of_cfsg`: T1 from the classification, and the consequences of T1. |
| `Erdos1162Unconditional.lean` | The main theorems without hypotheses. |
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
| `OrderMoments/` | The weighted form of T1 for the moments of `|H|`, the mean and the variance of `|H|`, and the bound for `θ_{1/2}/θ_0`. |
| `ConjugacyClasses/` | The number of conjugacy classes of subgroups and the statistics of a random conjugacy class. |
| `GroupTheory/` | Finite group theory used throughout. |
| `Certificates/` | Generated finite certificates: action tables, kernels and bindings. |
| `External/` | Code from other projects, with `NOTICE`. |

The library `Checks` (folder `Checks/`) holds the axiom audits and the challenge file described below.
The links `CFSG` and `Certificates` in this folder point into the AxiomMath dependency (see
[Building](#building)).

## What is checked

`lake build SymmetricSubgroupAsymptotics.Erdos1162Unconditional` compiles the whole proof: every
module of ours, all of AxiomMath's proof of the classification, and the TauCeti and Mathlib modules
they import, 249,781 Lake jobs in all. Then:

1. `#print axioms` of the forty theorems of `Erdos1162Unconditional.lean`, in a file that imports
   it, reports `propext`, `Classical.choice`, and `Quot.sound` for each.
2. `Checks/Erdos1162Audit.lean` prints the axioms of 163 theorems: the main theorems from the
   classification (in `Erdos1162.lean` and the `Classification` files of `OrderMoments` and
   `ConjugacyClasses`), the theorems without hypotheses named above, and theorems that they use.
   All 163 depend on the same three axioms.
3. `Checks/Erdos1162UnconditionalChallenge.lean` is `Erdos1162Unconditional.lean` with
   `import Comparator.Challenge` in place of `import Comparator.Solution`. AxiomMath's
   `Comparator/Challenge.lean` states `CFSGComparator.classification` with the proof `sorry`, and
   AxiomMath's `comparator.json` names `Comparator/Solution.lean` as its proof, with the permitted
   axioms `propext`, `Quot.sound`, and `Classical.choice`.
   `Checks/Erdos1162UnconditionalChallengeAudit.lean` reports that the forty theorems of this file
   depend on `propext`, `sorryAx`, `Classical.choice`, and `Quot.sound`, with `sorryAx` from
   `Comparator.Challenge`.

## Building

Some of AxiomMath's modules read data files by paths relative to the working directory, such as
`Certificates/Data/CFSGNative/Fi22Pinned/fi22-forms.txt`, and Lake runs Lean in the directory where
`lake build` is called. The links `CFSG` and `Certificates` in this folder point to the same
folders of the AxiomMath dependency in `.lake/packages/cfsg`, so these paths also resolve here. Run
`lake build` from this folder, `formal/`.

Of our modules and the AxiomMath modules they import, half need less than 2.5 GiB of memory and 99%
less than 7.3 GiB. Twenty-one need more than 16 GiB, the largest 26 GiB (AxiomMath's
`Certificates.Kernel.Sporadic.ON.TrNetChk`). The rest of AxiomMath's proof has more such modules,
and Lake compiles some of them together, such as the 18 checks
`CFSG.Certificates.Kernel.KDenseP.MonFiveB.R*` of up to about 20 GiB each.
`Erdos1162Unconditional.lean`, like any file that imports it, loads about 250,000 modules at once.
Lean then uses about 120 GB of memory, mostly the mapped `.olean` files, and about 1.24 million
memory mappings, more than Linux allows by default (`vm.max_map_count` is 1,048,576). Raise that
limit first, for example with `sudo sysctl -w vm.max_map_count=8388608`, or Lean stops with
`failed to read file`. The whole build takes about two days on 22 cores with 172 GiB of memory.

AxiomMath's repository has two pairs of files whose names differ only in letter case
(`CFSG/Certificates/Kernel/BabyMonster/Max2/data/r4.bin` and `R4.bin`, and `.../Fu/data/w.bin` and
`W.bin`), so build it on a case-sensitive file system. macOS's default file system is not.

```
lake exe cache get
lake build SymmetricSubgroupAsymptotics Checks.Erdos1162Audit Checks.Erdos1162UnconditionalChallengeAudit
lake build SymmetricSubgroupAsymptotics.Erdos1162Unconditional   # all of AxiomMath's proof
```

`lake build` compiles one module per core, and their memory adds up. If a compilation runs out of
memory, Lake finishes the others, and running `lake build` again compiles only what is missing. On a
machine with too little memory for that, `../scripts/build_lean.py` compiles the same modules several
at a time (at most eight by default), each with a memory limit. It starts a module only if the
compilations together are expected to stay under 40 GiB, and it stops one if they pass it:

```
python3 -B ../scripts/plan_lean.py . <logs>/graph.json
python3 -B ../scripts/build_lean.py <logs>/graph.json --log-dir <logs> --lake "$(elan which lake)"
```

`<logs>` must be outside the repository. A second run continues where the first stopped and
recompiles only modules whose sources, or whose imports, changed.
