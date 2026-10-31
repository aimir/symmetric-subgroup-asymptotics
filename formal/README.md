# Lean formalization

This Lean project proves the three statements T1, T2 and T3 of
[SPEC.md](../SPEC.md): the main theorem, the saddle-point formula and the
elementary formula. The final theorem takes seven published results as
explicit hypotheses, listed in
[Hypotheses of the final theorem](#hypotheses-of-the-final-theorem). Apart
from these it uses only Lean's standard axioms `propext`, `Classical.choice`
and `Quot.sound`.

The project uses Lean **4.30.0** and mathlib commit
`c5ea00351c28e24afc9f0f84379aa41082b1188f`; the exact dependencies are in
`lake-manifest.json`.

## Checking the proof

The checking scripts need Python 3.11 or later and a POSIX system with
`fcntl`, process groups and `ps`. With elan installed, download mathlib's
compiled files from this directory:

```sh
lake exe cache get
```

Check one module with [check_lean.py](../scripts/check_lean.py), from the
repository root:

```sh
python3 -B scripts/check_lean.py SymmetricSubgroupAsymptotics/FiniteGroupCertificates.lean \
  --log-dir ../lean-check-logs
```

To check a fresh checkout, use the closure script, which finds the local
imports and checks each module after the modules it imports:

```sh
python3 -B scripts/check_lean_closure.py --log-dir ../lean-check-logs --plan
python3 -B scripts/check_lean_closure.py --log-dir ../lean-check-logs --resume
```

The first command prints the order of the checks. The second checks every
module imported by the public root `SymmetricSubgroupAsymptotics.lean`. It
skips a module only if the log directory holds a record of a successful check
of the same source, keeps earlier logs, and stops at the first failure. To
check only what the final theorem needs, add
`--root SymmetricSubgroupAsymptotics.MarkedC4PublishedSevenTargets`. The
regression tests and the optional certificates have their own root modules.

The scripts limit the resources that Lean may use:

* one compiler at a time, with one thread;
* a memory limit of 16 GiB for the allocator, and a watchdog that stops the
  process group when its resident memory exceeds 16 GiB (the watchdog samples
  the memory use, so it is not a hard limit);
* a wall-clock limit of one hour per module.

Lower limits can be set with `--memory-mb` and `--rss-limit-mb`; values above
16384 are rejected. A certificate that needs more should be split. A failed
check does not overwrite the previous compiled file. Logs and check records
are written outside the repository. Do not run an unrestricted `lake build`,
which compiles many modules in parallel. Once mathlib's files are downloaded,
everything runs offline; there is no continuous integration. With
`--project-dir`, `check_lean.py` checks a file of a separate Lake project, which
may use another Lean version, under the same lock and limits. The tests of the
scripts run without Lean:

```sh
python3 -B scripts/test_check_lean.py
python3 -B scripts/test_check_lean_native.py
python3 -B scripts/test_check_lean_closure.py
```

A successful check of a module does not show which axioms its theorems use.
Some older certificates use `native_decide`, which adds an axiom of its own;
the final theorems use none of them, and certificates should be checked with
`decide +kernel`. Use `#print axioms` on the exported theorems. A theorem whose statement mentions a
whole list of groups depends on every entry of the list, so theorems about
single entries and theorems about lists should be audited separately.

## Statements

[Statements.lean](SymmetricSubgroupAsymptotics/Statements.lean) defines the
statements of [SPEC.md](../SPEC.md), in the namespace
`SymmetricSubgroupAsymptotics`:

| Declaration | Meaning |
|---|---|
| `T1` | The main theorem: $s_n = L_n(1+O(2^{-cn}))$. |
| `T2` | The saddle-point formula, with relative error $O(1/n)$. |
| `T3` | The elementary formula, with its first correction and relative error $O(n^{-1/2})$. |
| `DefinitionChecks` | The definitions are meaningful: finiteness, the formula for the number of subspaces, positivity, existence and uniqueness of the saddle point, and convergence. |
| `AllTargets` | `DefinitionChecks`, `T1`, `T2` and `T3` together. |

Defining these propositions does not prove them. Details of the definitions:

* `subgroupCount` counts the terms of type `Subgroup (Equiv.Perm (Fin n))`.
* The number of subspaces of $\mathbb F_2^r$ is defined by the explicit
  rational expression

      G_r = sum_(k=0)^r product_(i=0)^(k-1) (2^r - 2^i)/(2^k - 2^i)

  (`binaryGaussianCoefficient` for each product, `binaryGaussianSum` for the
  sum; the empty product is one, and all denominators are positive). The
  definition `binarySubspaceCount`, which counts subspaces directly, is used
  only to prove that the two agree; the statements do not depend on it.
* `criticalCoefficient` is the finite rational sum defining $c_m$;
  `parityCoefficient` avoids subtracting from zero in natural numbers.
* `saddleRadius r` is the infimum of the $x\ge0$ with `saddleMean x` $\ge r$.
  This avoids assuming that a root exists; `DefinitionChecks` requires it to
  be the unique positive solution of the saddle-point equation for $r>0$.
  `saddleBenchmark` sets its first two values to one.
* `eulerProduct`, `kappaEven`, `kappaOdd` and `residueConstant` are defined by
  their infinite products and theta series. Their convergence and positivity
  are proved, so the default value Lean assigns to a divergent sum plays no
  role.
* `elementaryBenchmark` is $M_n$, with $M_0=1$. `firstCorrection` is computed
  in the reals, so the negative correction for even $n$ is kept. Fractional
  powers and divisions are real.

In each statement the constants are quantified before $n$, so the bounds are
uniform in the parity and the residue class of $n$.
[Targets.lean](SymmetricSubgroupAsymptotics/Targets.lean) proves that the
statements are equivalent to the versions with a single common threshold in
Section 5 of the specification. `AllTargets` contains the definition checks
as conclusions, not hypotheses.

## Hypotheses of the final theorem

The final theorems are
[`T1_of_seven_published_inputs`](SymmetricSubgroupAsymptotics/MarkedC4PublishedSevenTargets.lean)
and `allTargets_of_seven_published_inputs`. Their hypotheses are the
following seven published results. They are parameters of the theorems, not
axioms.

| Lean hypothesis | Statement | Source |
|---|---|---|
| [`lit : PreE7CharacterPublishedInputs`](SymmetricSubgroupAsymptotics/CharacterLiteratureProvedBinary.lean) | A subgroup of $S_b$, $b\ge4$, has at most $5^{(b-1)/3}$ conjugacy classes. | Garonzi–Maróti, Theorem 1.1. The other fields of this structure (two bounds for abelian quotients and the bound for nilpotent groups) are proved. |
| [`hAG : PublishedAschbacherGuralnickSolubleGeneration`](SymmetricSubgroupAsymptotics/MarkedC4AschbacherGuralnickSolubleGeneration.lean) | Every finite group is generated by a soluble subgroup and one further element. | Aschbacher–Guralnick, J. Algebra 77 (1982), 189–201; RDT Theorem 8.4, p.32. The field recording that the ambient group is recovered is proved. |
| [`hExceptionalOrbits : TraceyCorollaryThreeTwelveRawInput`](SymmetricSubgroupAsymptotics/TraceyCorollaryThreeTwelveRaw.lean) | A transitive group of degree $3\cdot2^m$ with no soluble transitive subgroup has a soluble subgroup with the orbits of TR Corollary 3.12, for a Mersenne prime $2^a-1$ with $a\ge3$. | TR Corollary 3.12, p.17, with Theorem 1.8 and Corollary 3.11, which exclude $p=3$. Corollary 3.12 alone does not give $a\ge3$. |
| [`hLMM : LucchiniMenegazzoMorigiTransitiveCountInput`](SymmetricSubgroupAsymptotics/Non2PreE7MenuMassAggregation.lean) | The number of transitive subgroups of $S_n$ is $2^{o(n^2)}$. | Lucchini–Menegazzo–Morigi, Bull. London Math. Soc. 32 (2000), 191–195. The bound $2^{Cn^2/\sqrt{\log n}}$ for subgroups (not conjugacy classes) is stated in RDT, introduction, p.2. LIT-TRANSITIVE-COUNT. |
| [`hTraceyPerm : TraceyPermutationGeneratorInput`](SymmetricSubgroupAsymptotics/TraceyAffineInducedModuleInput.lean) | A transitive group of degree $w\ge2$ is generated by $\lceil w/\sqrt{\log w}\rceil$ elements. | A weakening of TR Theorem 1.1(1), whose constant is $c<1$; not the sharper bound of Tracey (2021). |
| [`hSimpleIndex : PrimitiveSocleRawStructure.PublishedSimpleIndexBounds`](SymmetricSubgroupAsymptotics/PrimitiveSocleRawSimpleIndex.lean) | A nonabelian finite simple group $T$ whose least proper subgroup index is $\ell$ satisfies $\ell^2<\lvert T\rvert$ and $\lvert\mathrm{Out}(T)\rvert\le3\log\ell$. | Ballester-Bolinches–Esteban-Romero–Jiménez-Seral, Theorem A(4), p.4 of arXiv:2203.16976v2. LIT-SIMPLE-INDEX. The bound $\ell\ge5$ and all consequences used are proved. |
| [`hMN : McIverNeumannPermutationGeneratorBound`](SymmetricSubgroupAsymptotics/McIverNeumannPermutationSection.lean) | Every subgroup of $S_w$ other than $S_3$ itself is generated by $\lfloor w/2\rfloor$ elements. | Blackburn–Neumann–Venkataraman, *Enumeration of Finite Groups* (2007), Lemma 5.2, with proof reference Cameron–Solomon–Turull, J. Algebra 127 (1989), §4. LIT-MCIVER-NEUMANN. |

Abbreviations: RDT is Roney-Dougal–Tracey, arXiv:2503.05416v1; TR is
Tracey's 2018 paper on generating transitive groups, with page numbers of the
linked author manuscript; HRD is Holt–Roney-Dougal (2013); GPRV is
Glasby–Praeger–Rosa–Verret (2018); PRIM and TRANS are the published
classifications of primitive and transitive groups with the libraries PrimGrp
3.4.4 and TransGrp 3.6.5; CLASS is the class-number bound of Garonzi–Maróti
together with Maróti's bound for nilpotent groups. Full references are in
[provenance/LITERATURE.md](../provenance/LITERATURE.md).

None of the hypotheses mentions a list of groups, a bound specific to this
project, the moment bound of Section S14, or any of the targets. No
classification of primitive or transitive groups is a hypothesis. The
hypotheses do not include the bound $s_n\le2^{n^2/16+O(n^{3/2})}$ of RDT,
which is proved from `hAG`, the composition-length bound of GPRV, the bound
of HRD for generators of normal subgroups of primitive groups, or the theorem
that finite simple groups are generated by two elements. Lower-level theorems
in the project still take some of these results as hypotheses; the final
theorems prove them or avoid them. The older exports with eleven hypotheses
remain available.

### Published results proved in Lean

| Result | Lean proof |
|---|---|
| Burnside: groups of order $p^aq^b$ are soluble. | [`burnsideTwoPrimeSolvability`](SymmetricSubgroupAsymptotics/BurnsideTwoPrimeSolvability.lean), from the `odd-order-lean` proof of Klatzco and Kirov. |
| Clifford's theorem over any field: the restriction to a normal subgroup is semisimple, with conjugate constituents. | [`CliffordRawRestriction.proved`](SymmetricSubgroupAsymptotics/CliffordRestriction.lean), from the FormaTheoria proof and an adapter to arbitrary fields. |
| A group of order $2^\ell$ has at most $8\cdot2^{2\ell+\ell^2/4}$ normal subgroups. | [`fusariSpigaBinaryNormalSubgroup`](SymmetricSubgroupAsymptotics/BinaryNormalSubgroupBound.lean), from the stronger theorem of Palcoux and Spiga on subgroup intervals, with coefficient $7.371968802<8$. |
| $\mathrm{PSL}_3(F)$ is simple for every field $F$. | [`ProjectiveThreeSimplicity.simple`](SymmetricSubgroupAsymptotics/ProjectiveThreeSimplicity.lean), from [generation by elementary matrices and perfectness](SymmetricSubgroupAsymptotics/SLThreeElementaryGeneration.lean), mathlib's Iwasawa criterion and backported results on projective actions (Apache licence). No ATLAS code is used. |
| $\mathrm{PGL}_2(5)\cong S_5$. | [`PGLTwoFiveIsomorphism.publishedProjectiveIsomorphism`](SymmetricSubgroupAsymptotics/PGLTwoFiveIsomorphism.lean), from the action on the six points of the projective line and a proof that every subgroup of order 120 of $S_6$ is isomorphic to $S_5$. |
| A faithful affine action of degree five is $C_5$, $D_{10}$ or the natural action of $F_{20}$, the last up to conjugacy in $S_5$. | [`DegreeFiveAffineClassification.classification`](SymmetricSubgroupAsymptotics/DegreeFiveAffineClassificationComplete.lean). |
| A soluble subdirect product has socle length at most the largest socle length of a factor (RDT Lemma 8.5). | [`publishedSolubleSubdirectHeight`](SymmetricSubgroupAsymptotics/SolubleSubdirectSocleHeight.lean), for the upper socle series. |
| A transitive group of degree six with three blocks of size two is isomorphic to one of seven groups. | [`DegreeSixThreePairClassificationProof.representativeClassification`](SymmetricSubgroupAsymptotics/DegreeSixThreePairClassificationProof.lean), using $C_2\wr S_3\cong S_4\times C_2$. Both actions of $S_4$ are kept. |
| A transitive group of degree six with two blocks of size three, in the case where the kernel of the action on the blocks induces nontrivial signs on them, is isomorphic to one of four groups. | [`publishedDegreeSixThreeByTwoAffineClassification`](SymmetricSubgroupAsymptotics/DegreeSixThreeByTwoClassificationProof.lean). |
| Every transitive group of degree eight that is not a 2-group is conjugate in $S_8$ to one of 24 fixed groups. | [`S8TransitiveCanonicalCoverage.publishedClassification`](SymmetricSubgroupAsymptotics/S8TransitiveCanonicalCoverage.lean), through a transitive 2-subgroup, the classification of transitive 2-groups of degree eight and explicit conjugating permutations. |
| An abelian $p$-quotient of a subgroup of $S_n$ has order at most $p^{\lfloor n/p\rfloor}$; in particular an abelian 2-quotient has order at most $2^{n/2}$. | [`abelian_pQuotient_card_le`](SymmetricSubgroupAsymptotics/PermutationAbelianQuotientOrderBound.lean). |
| A transitive 2-group of degree eight with a normal subgroup of excess two (RDT Definition 5.1) is the Heisenberg group $E_8$ of RDT, whose centre equals its derived subgroup and has order two. | [`publishedDegreeEightExceptional`](SymmetricSubgroupAsymptotics/RDTDegreeEightExceptionalProof.lean), by checking all 26 transitive 2-groups of degree eight; for the other 25, every normal subgroup is the normal closure of at most three elements. |
| Kovács–Praeger: an abelian quotient of a subgroup of $S_n$ has order at most $3^{n/3}$. | [`kovacsPraegerAbelianizationBound`](SymmetricSubgroupAsymptotics/KovacsPraegerAbelianizationProof.lean). |
| Žmud′: if the socle is the normal closure of $t$ elements, there are $t$ complex irreducible representations whose sum is faithful. | [`zmudFaithfulCharacterTupleInput_proved`](SymmetricSubgroupAsymptotics/ZmudFaithfulCharacterProof.lean), including $t=0$. |
| RDT Theorem 4.6, the bound for the number of epimorphisms between 2-groups with factors of bounded order. | [`rdtTheorem46BinaryInput_proved`](SymmetricSubgroupAsymptotics/RDTBoundedFactorEpimorphismProof.lean); its constants depend only on the bound for the factors. |
| Maróti: a nilpotent subgroup of $S_n$ has at most $(38/25)^n$ conjugacy classes. | [`nilpotentConjugacyClassInput`](SymmetricSubgroupAsymptotics/NilpotentConjugacyClassProof.lean). |
| If $N\le G'$ is normal in a transitive 2-group $G$ of degree $n$, then $d_G(N)\le\lfloor n/4\rfloor$. | [`publishedDerivedNormalQuarterBinary_proved`](SymmetricSubgroupAsymptotics/BinaryDerivedNormalQuarterProof.lean), by induction on the degree. |
| O'Nan–Scott: a primitive group is affine, or its socle is $T^k$ with the stated degrees and the quotient by the socle embeds in $\mathrm{Out}(T)\wr S_k$. | [`publishedONanScottStructure`](SymmetricSubgroupAsymptotics/PrimitiveSocleRawONanScottProof.lean), without the classification of finite simple groups. Both minimal normal subgroups are kept when there are two. |
| Tracey's bounds for the generators of submodules of induced modules (TR Theorem 1.6 and its corollaries). | [`traceyRefinedInducedModuleInput_proved`](SymmetricSubgroupAsymptotics/TraceyRefinedInducedModuleProof.lean); the half and logarithmic bounds follow in [`TraceyRefinedInputConsequences`](SymmetricSubgroupAsymptotics/TraceyRefinedInputConsequences.lean). |
| The two consequences of Tracey's formula for soluble transitive groups that the proof uses. | [`traceySolublePermutationFormulaRawInput_proved`](SymmetricSubgroupAsymptotics/TraceySolublePermutationFormulaProof.lean) and [`degreeFourCoreInduced_uniform_half`](SymmetricSubgroupAsymptotics/PrimitiveAffineDegreeFourCoreCapacityProof.lean). The stronger statement for every soluble orbit is not used and not claimed. |
| RDT Proposition 5.3, the classification of normal subgroups of excess at least one in transitive 2-groups. | [`publishedProposition53Binary_proved`](SymmetricSubgroupAsymptotics/BinaryExcessProposition53Proof.lean). RDT Theorem 5.5(ii) follows (`publishedTheorem55Binary_of_proposition53`). |
| RDT Theorem 5.7, including the exceptional case of degree eight. | [`publishedTheorem57Binary_proved`](SymmetricSubgroupAsymptotics/BinaryNormalFTheorem57Proof.lean). |
| RDT Theorem 1: $s_n\le2^{n^2/16+O(n^{3/2})}$. | [`ordinarySubgroupUpper_of_soluble_generation`](SymmetricSubgroupAsymptotics/CFSGOrdinarySubgroupUpperFromSoluble.lean), from `hAG` alone; see below. |

All of these have audits with the standard axioms only. Proofs taken from
other projects, and backports from mathlib, are in `External/`; their
revisions, authors, licences and changes are listed in
[External/NOTICE](SymmetricSubgroupAsymptotics/External/NOTICE).

### Results replaced by other arguments

The paper uses some published results, and classifications of small groups,
that the Lean proof avoids. The main replacements:

* **The bound** $s_n\le2^{n^2/16+O(n^{3/2})}$. For each fixed orbit-length
  cutoff $C$, the nilpotent subgroups of $S_b$ whose orbits have length less
  than $C$ number at most $2^{b^2/16+A_Cb\log(b+2)}$. A constructed family of
  $2^{O(b\log^4(b+2))}$ soluble subgroups of $S_b$, such that every soluble
  subgroup lies in one of them, and the generator bound for large orbits
  (Lemma S14.3) complete the proof
  ([`CFSGOrdinarySubgroupUpperFromSoluble`](SymmetricSubgroupAsymptotics/CFSGOrdinarySubgroupUpperFromSoluble.lean)).
* **Generators for soluble groups with large orbits** (RDT Proposition 6.2):
  proved as in Lemma S14.3, with constant 1280, from bounds on the order and
  rank of soluble primitive groups
  ([`CFSGSolubleOrbitFinal`](SymmetricSubgroupAsymptotics/CFSGSolubleOrbitFinal.lean)).
* **Nilpotent supplements** (RDT Theorem 7): replaced by Lemma S14.4. A finite
  soluble group of socle length at most $L$, whose subgroups have chief
  factors of order at most $B$ and whose abelian sections have at most $M$
  prime factors, has a nilpotent subgroup that together with
  $L(B!+1)\lfloor\sqrt M\rfloor$ further elements generates it
  ([`bounded_nilpotent_core_generation`](SymmetricSubgroupAsymptotics/BoundedNilpotentCoreGeneration.lean)).
  The moment bound uses $L=B=C!$ and $M=2b$
  ([`CFSGConstructedContainersGlobal.marked_bound`](SymmetricSubgroupAsymptotics/CFSGConstructedContainersGlobal.lean));
  only a fixed constant changes. The sharper bound
  $4\,\mathrm{sl}(G)\sqrt{\mathrm{ma}(G)}$ of RDT is not claimed.
* **Soluble containers in the moment bound** (RDT Theorem 8.6(i), due to
  Pyber, and LIT-TRANSITIVE-COUNT): the Lean proof constructs at most
  $2^{4096\,b\log(b+2)^4}$ soluble groups such that every soluble subgroup of
  $S_b$ lies in one of them
  ([`CFSGSolubleWreathContainersRate`](SymmetricSubgroupAsymptotics/CFSGSolubleWreathContainersRate.lean)),
  and encodes each subgroup through one of them
  ([`CFSGConstructedSolubleContainersMoment`](SymmetricSubgroupAsymptotics/CFSGConstructedSolubleContainersMoment.lean)).
  The count of transitive groups is still used for the actions that are not
  2-groups.
* **Dixon's bound** $|G|\le24^{n/3}$ for soluble $G\le S_n$: proved from the
  structure of soluble primitive groups and induction on blocks and orbits
  ([`ElementaryDixonOrderWithoutCatalogue`](SymmetricSubgroupAsymptotics/ElementaryDixonOrderWithoutCatalogue.lean)).
* **Automorphisms of simple groups**: the proof needs only
  $|\mathrm{Aut}(S)|\le|S|^2$, which follows from `hSimpleIndex`
  ([`CFSGSimpleAutomorphismOrderBound`](SymmetricSubgroupAsymptotics/CFSGSimpleAutomorphismOrderBound.lean)),
  so the theorem that simple groups are generated by two elements is not
  used. The coefficient three in the semisimple estimates is unchanged.
* **Relative 3-ranks of normal subgroups of primitive groups** (Lemma S3.3):
  the bound $20\delta_G(N)<3w$ for degree $w\ge34$ is proved from the order of
  $\mathrm{GL}_d(p)$ in the affine case and of the quotient by the socle
  otherwise
  ([`CFSGPrimitiveRelativeThreeHeadTail`](SymmetricSubgroupAsymptotics/CFSGPrimitiveRelativeThreeHeadTail.lean)),
  instead of the bound of HRD. The proof uses the bound away from degrees 10
  and 12, and treats the primitive groups of these degrees with nonabelian
  socle separately
  ([`MarkedMomentComponentExhaustionWithoutCatalogue`](SymmetricSubgroupAsymptotics/MarkedMomentComponentExhaustionWithoutCatalogue.lean));
  the case of degree 18 uses
  [`DegreeEighteenHeadFromActualSmallConsumers`](SymmetricSubgroupAsymptotics/DegreeEighteenHeadFromActualSmallConsumers.lean).
  The 253-group check of the paper is not used.
* **Composition factors of order three** (Lemma S3.3): the bounds are proved
  from the same orders, for every chief series
  ([`CFSGSufficientPrimitiveWeightsOrder`](SymmetricSubgroupAsymptotics/CFSGSufficientPrimitiveWeightsOrder.lean)),
  without GPRV or the 336-group check.
* **Affine groups** (Sections S6–S8): the estimates for primitive and
  imprimitive affine actions are assembled in
  [`CFSGSufficientAffineConsumerOrderAssembly`](SymmetricSubgroupAsymptotics/CFSGSufficientAffineConsumerOrderAssembly.lean),
  keeping every block system, normal subgroup and translation subgroup. They
  use divisors of $|\mathrm{GL}_d(p)|$ in general, Clifford's theorem in
  dimensions five and six over $\mathbb F_2$ (Lemma S6.6), and at degree 81
  the divisor $|\mathrm{GL}_4(3)|=24261120$, which gives at most 17
  composition factors and the bound $18\log(3)/3<9.6$ of Theorem S6.3
  ([`CFSGPrimitiveAffineEightyOneOrderSource`](SymmetricSubgroupAsymptotics/CFSGPrimitiveAffineEightyOneOrderSource.lean)).
  Neither GPRV nor the theorem of Halasi and Maróti is used.
* **Degrees 8, 16 and 27**: the subgroups of $\mathrm{GL}_3(2)$ fall into 15
  conjugacy classes, all checked; invariant flags of subspaces exclude twelve,
  and explicit isomorphisms of modules identify the other three. Degree 16
  keeps the translation subgroup and uses $\mathrm{GL}_4(2)\cong A_8$
  ([`PrimitiveAffineActualConsumerAssembly`](SymmetricSubgroupAsymptotics/PrimitiveAffineActualConsumerAssembly.lean));
  degree 27 uses the structure of $\mathrm{GL}_3(3)$.
* **Quotients by the socle** (Theorem S5.2): the weaker inequality
  $3q\le2r$ suffices and is proved without the 116-group check
  ([`primitiveComponentExhaustion_without_composition`](SymmetricSubgroupAsymptotics/PrimitiveComponentExhaustionWithoutComposition.lean)).
* **Transitive groups of degrees 12 and 16** (Sections S11 and S12): the
  estimates for 12 and 16 blocks of size two are proved through a minimal
  block system, without the 301 groups of degree 12 or a list of the groups
  of degree 16
  ([`DegreeTwoSourceWithoutTwelveOrSixteenCatalogue`](SymmetricSubgroupAsymptotics/DegreeTwoSourceWithoutTwelveOrSixteenCatalogue.lean)).

The full classifications of primitive groups of degrees 6 and 9, of
primitive groups with socle of bounded size, and of small affine groups remain
available as optional theorems with these classifications as hypotheses; the
final theorems do not use them. The odd Hall subgroups and the transport of
induced modules used by the soluble estimates are proved, including the
trivial cases.

## Proof organization

The final theorem is assembled in four steps.

1. The published results proved in Lean, the classifications in degrees five,
   six and eight, and the seven hypotheses give the data for small affine
   groups, the structure of primitive groups with nonabelian socle, the
   bound $5s/16$ of Section 6, and the consequence of Clifford's theorem used
   for wreath products.
2. The estimates for primitive and imprimitive affine actions give a bound
   for every transitive action, keeping its normal subgroups, its module
   structure, its weight $|N(U)|^{-1}$ and its quotient maps.
3. The recurrence bounds of Section 5, the sums over lists of actions, the rank bounds for
   2-groups and the moment bound of Section S14 give the bound for the
   remainder and the recurrence of Theorem 10.1.
4. The count of critical subgroups and the recurrence prove T1. The
   saddle-point and elementary transfers then give `AllTargets`.

| Part | Main modules | Role |
|---|---|---|
| Definitions | [Statements](SymmetricSubgroupAsymptotics/Statements.lean), [DefinitionsVerified](SymmetricSubgroupAsymptotics/DefinitionsVerified.lean) | Subgroup counts, the explicit formulas and the definition checks. |
| Analysis | [ShiftedCoefficientRatio](SymmetricSubgroupAsymptotics/ShiftedCoefficientRatio.lean), [SaddleBenchmarkEstimates](SymmetricSubgroupAsymptotics/SaddleBenchmarkEstimates.lean), [ElementaryBenchmarkEstimates](SymmetricSubgroupAsymptotics/ElementaryBenchmarkEstimates.lean) | Coefficient estimates and the passage from T1 to T2 and T3. |
| Final assembly | [T1RelativeClosure](SymmetricSubgroupAsymptotics/T1RelativeClosure.lean), [MarkedC4PublishedSevenTargets](SymmetricSubgroupAsymptotics/MarkedC4PublishedSevenTargets.lean) | The remainder estimate and the final theorems. |
| Affine actions | [PrimitiveAffinePrimitiveConsumer](SymmetricSubgroupAsymptotics/PrimitiveAffinePrimitiveConsumer.lean), [PrimitiveAffineImprimitiveComponentTransfer](SymmetricSubgroupAsymptotics/PrimitiveAffineImprimitiveComponentTransfer.lean) | Primitive affine actions, and imprimitive actions through their block systems, including small blocks and 2-groups. |
| Small affine groups | [SmallAffineCanonicalReceipt](SymmetricSubgroupAsymptotics/SmallAffineCanonicalReceipt.lean), [DegreeTwentyFiveActualProjectiveData](SymmetricSubgroupAsymptotics/DegreeTwentyFiveActualProjectiveData.lean), [PrimitiveAffineCanonicalFiniteLiterature](SymmetricSubgroupAsymptotics/PrimitiveAffineCanonicalFiniteLiterature.lean) | The 34 small affine representatives, the scalar subgroup and chief-factor bound in degree 25, and the data for small affine groups. |
| Nonabelian socle | [PrimitiveSocleRawDichotomy](SymmetricSubgroupAsymptotics/PrimitiveSocleRawDichotomy.lean), [PrimitiveSocleRawProfile](SymmetricSubgroupAsymptotics/PrimitiveSocleRawProfile.lean) | The socle and the quotient by it, with the degree bounds of Lemma S5.1. |
| Module results | [TraceyExceptionalThreeFromRaw](SymmetricSubgroupAsymptotics/TraceyExceptionalThreeFromRaw.lean), [CliffordActualRetainedConstituent](SymmetricSubgroupAsymptotics/CliffordActualRetainedConstituent.lean) | The bound $5s/16$ and the faithfulness of a Clifford constituent in a wreath product. |
| Blocks of size two | [PrimitiveAffineDegreeTwoClosedSourceAssembly](SymmetricSubgroupAsymptotics/PrimitiveAffineDegreeTwoClosedSourceAssembly.lean), [DegreeSixteenCompleteGeometricSource](SymmetricSubgroupAsymptotics/DegreeSixteenCompleteGeometricSource.lean) | Actions with blocks of size two; the second module supplies the case of sixteen blocks. |
| Lists for blocks of size two | [PrimitiveAffineDegreeTwoTwelveJointComplete](SymmetricSubgroupAsymptotics/PrimitiveAffineDegreeTwoTwelveJointComplete.lean), [SixPairActualCompleteRepresentativeSource](SymmetricSubgroupAsymptotics/SixPairActualCompleteRepresentativeSource.lean), [PairedEightActualRepresentativeSource](SymmetricSubgroupAsymptotics/PairedEightActualRepresentativeSource.lean) | Every entry of the joint list, and uniform arguments for six and eight blocks, without lists of 182 or 527 actions. |
| Blocks of size three and four | [PrimitiveAffineDegreeThreeConcreteSource](SymmetricSubgroupAsymptotics/PrimitiveAffineDegreeThreeConcreteSource.lean), [PrimitiveAffineDegreeFourPublishedResidueSource](SymmetricSubgroupAsymptotics/PrimitiveAffineDegreeFourPublishedResidueSource.lean) | The other small blocks. |
| Moment bound | [MarkedC4RDTAssembly](SymmetricSubgroupAsymptotics/MarkedC4RDTAssembly.lean), [MarkedC4PublishedBoundedWordReduction](SymmetricSubgroupAsymptotics/MarkedC4PublishedBoundedWordReduction.lean) | The moment bound of Section S14, from results about permutation groups that do not mention homomorphisms to $C_4$. |

Lower-level theorems keep hypotheses that the final assembly supplies. For
example, `source_of_sixteenPairSource` takes data supplied by
`DegreeSixteenCompleteGeometricSource.residualSource`. Such hypotheses are not
hypotheses of the final theorem.

### Other files

| Path | Contents |
|---|---|
| `SymmetricSubgroupAsymptotics.lean` | The public root: imports the final theorems and the statements with a common threshold. Optional certificates have their own roots. |
| `SymmetricSubgroupAsymptotics/` | Definitions, analytic estimates, group theory, finite certificates and the final assembly. |
| `SymmetricSubgroupAsymptotics/External/` | Proofs taken from other projects, models of finite simple groups and backports from mathlib, with their notices. |
| `SymmetricSubgroupAsymptotics/External/CFSG/` | Models of the finite simple groups and a statement of the classification, at the revision recorded in [CFSG_SOURCE.md](../provenance/CFSG_SOURCE.md). They are definitions; the final theorems do not assume the statement. See [below](#optional-work-on-the-classification-of-finite-simple-groups). |
| `lean-toolchain`, `lakefile.lean`, `lake-manifest.json` | The compiler version, package configuration and dependencies. |
| `../scripts/check_lean.py` | Checks one module with the resource limits above. |
| `../scripts/check_lean_closure.py` | Orders the checks of a set of modules and resumes after an interruption. |
| `../computations/python/` | Programs that generate the finite certificates. |

## Finite certificates

The Lean development checks all 108 cases for blocks of size four, the 283
transitive groups of degree twelve of Lemma S11.6(i) as actions on twelve
blocks of size two, and all 34 small affine representatives. The cases with blocks of size three, and the
actions with six, eight and sixteen blocks of size two, are proved for all
groups. For sixteen blocks the proof uses a minimal block system of the action
on the blocks: it is primitive, or has eight blocks of size two, four of size
four, or two primitive blocks of size eight. An older list for this case was
incomplete and is not used.

A certificate for a fixed group and the completeness of a list of groups are
different claims. The Lean kernel checks the numerical and structural claims
for each group in a list; completeness is proved separately, as described
above. A program that writes a certificate, or an old compiled file, does not
prove a newly edited Lean theorem.

The bound for chief factors of small affine groups uses
Lemma S6.5, either in the group or in a quotient with a unique minimal normal
subgroup. It allows central abelian factors, as in $\mathrm{GL}_2(4)$ and
$\mathrm{GL}_3(3)$, and does not require every nontrivial normal subgroup to
contain a nonabelian simple subgroup. The argument in degree 25 also covers
nonsplit extensions by scalars.

The program for the small affine certificates is
[export_lean_small_affine_soluble_order.py](../computations/python/export_lean_small_affine_soluble_order.py).
It writes the certificate for one selected group, and `--verify-existing`
checks an existing one. The old programs that computed complete action tables
and all lifts of normal subgroups are disabled.

## Verification record

This record is historical: it describes checks made on 22 October 2026, at
the revisions named, and says nothing about later changes to the source.

**Modules.** At commit `3185df86`, when the public root exported the
theorems with eight hypotheses, all 10,825 modules it imported were checked
against their sources: each compiled file, its direct dependencies and the
toolchain matched the record of a successful check. Records of earlier checks
were reused where the files had only moved, with evidence of the move; the
other modules were checked again, one at a time. The sources checked were
tracked in the repository. Optional modules outside this set were not
covered. No later check of the whole import closure is recorded here.

**Axioms.** When the seven-input theorems were exported (commit `cfe60326`,
the same day), `#print axioms` for `T1_of_seven_published_inputs`,
`allTargets_of_seven_published_inputs`, `T2_of_T1`, `T3_of_T1`,
`allTargets_iff_T1` and `definitionChecks` reported exactly `propext`,
`Classical.choice` and `Quot.sound`. The audit ran under the resource limits
above. Logs and check records are kept outside the repository. The compiled
files of Lean and mathlib were not rebuilt or checked against their sources.

**Since then.** The import closure of the public root has changed; at commit
`ec2cef2b` it has 10,903 local modules. That is a count of imports, not a
verification: a revision is verified only by running the closure check of
[Checking the proof](#checking-the-proof) on it.

This shows that the final theorems use no further axioms and no accepted
results of native computation. It does not prove the seven hypotheses. The
result is a proof relative to those seven published results.

## Optional work on the classification of finite simple groups

Two of the seven hypotheses, the theorem of Aschbacher and Guralnick and the
bounds of Ballester-Bolinches, Esteban-Romero and Jiménez-Seral, are proved in
the literature using the classification of finite simple groups (CFSG). Part
of the project works towards proving them from an explicit statement of the
classification. The final theorems do not need this work: they import the
statement and the models of the simple groups as definitions, and some of the
family results, but do not assume the classification. The theorem described
below and most family results are outside the imports of the public root.
This section describes the state at commit `bfa02d46` (29 October 2026).

**The statement of the classification.** `External/CFSG/` contains matrix
models of the finite simple groups and the statement that every finite
simple group is isomorphic to an alternating group, a group of Lie type given
by one of the models, or a sporadic group. It is fixed at commit
`25507f8795f2e499b392f3312a576538e1c5ef78`
([CFSG_SOURCE.md](../provenance/CFSG_SOURCE.md)). The statement gives no
property of the groups: each needed property has to be proved for each family.
[`CFSGSharedInfrastructure`](SymmetricSubgroupAsymptotics/CFSGSharedInfrastructure.lean)
imports the shared results.

**What is used instead of the two hypotheses.** For the theorem of Aschbacher
and Guralnick it suffices to show that each nonabelian simple group $T$ has a
Sylow subgroup whose normalizer $N$ is soluble and satisfies
$T=\langle N,N^g\rangle$ for some $g\in T$
([`SolubleSylowNormalizerPrime`](SymmetricSubgroupAsymptotics/SolubleSylowNormalizerPrime.lean), with the induction in
[`SolubleSylowNormalizerSuzuki`](SymmetricSubgroupAsymptotics/SolubleSylowNormalizerSuzuki.lean)). This is weaker than generation by two
conjugate Sylow subgroups with soluble normalizers, the condition used
earlier. For the bounds of Ballester-Bolinches et al., the proof needs only
$\ell^2<|T|$ and the weaker bound $|\mathrm{Out}(T)|\le3\log\ell$ for
$\ell<27$, $|\mathrm{Out}(T)|\le6\log\ell$ in general, and
$|\mathrm{Out}(T)|\le24$ for $\ell<30$; the final theorems follow from this
weaker form
([`CFSGSufficientPublishedTargetsOrder`](SymmetricSubgroupAsymptotics/CFSGSufficientPublishedTargetsOrder.lean)).

**The current theorem.**
`Non2UnipotentPrefixFiniteMenu.T1_of_three_published_inputs_cfsg_and_remaining_soluble_normalizer_pairs`,
in [`CFSGSolubleSylowNormalizerT1Reduction`](SymmetricSubgroupAsymptotics/CFSGSolubleSylowNormalizerT1Reduction.lean), proves T1, and the companion
theorem `allTargets_of_three_published_inputs_cfsg_and_remaining_soluble_normalizer_pairs`
proves all targets. Its hypotheses are the classification, three of the
published hypotheses (Garonzi–Maróti and the two results of Tracey), and two
hypotheses about sporadic groups:

1. each of the 12 sporadic groups $J_3$, $J_4$, $Co_1$, $Co_2$, $Co_3$, $HS$,
   $McL$, $He$, $HN$, $Ly$, $Th$ and $M$ has a Sylow subgroup with the
   property above;
2. the 21 sporadic groups other than the Mathieu groups satisfy the index and
   outer-automorphism bounds above.

The other four published hypotheses are not needed. Those of
Aschbacher–Guralnick and Ballester-Bolinches et al. follow from the
classification and these two hypotheses. The count of transitive groups of Lucchini, Menegazzo and Morigi,
in the form $2^{o(n^2)}$ that the proof needs, is proved from the
classification
([`CFSGTransitiveSubquadraticCount`](SymmetricSubgroupAsymptotics/CFSGTransitiveSubquadraticCount.lean)). The generator bound of McIver and
Neumann is proved from the classification and Tracey's bound for transitive
groups ([`TraceyPublished2018BoundedSharpCFSG`](SymmetricSubgroupAsymptotics/TraceyPublished2018BoundedSharpCFSG.lean)). The theorem is therefore
not a proof from the classification alone. The theorems of the public root
are unchanged and still have seven hypotheses.

**Status by family.** "Done" means proved for every rank and field in the
family. Here $K$ is the field of definition and $f$ the degree of the field
extension.

| Family | A Sylow subgroup with the property above | $\ell^2<\lvert T\rvert$ | Bound for $\lvert\mathrm{Out}(T)\rvert$ |
|---|---|---|---|
| Alternating | done ([`CFSGAlternatingGoodSylow`](SymmetricSubgroupAsymptotics/CFSGAlternatingGoodSylow.lean)) | done | done |
| $A_n(q)$, $B_n(q)$, $C_n(q)$, Suzuki ${}^2B_2$ | done ([`CFSGClassicalGoodSylowReduction`](SymmetricSubgroupAsymptotics/CFSGClassicalGoodSylowReduction.lean)) | done | done ([`CFSGClassicalSufficientSimpleIndexReduction`](SymmetricSubgroupAsymptotics/CFSGClassicalSufficientSimpleIndexReduction.lean)) |
| $D_n(q)$ | done | done | done for $n\ge5$; for $D_4$ the weaker bound $\lvert\mathrm{Out}\rvert\le24\lvert\mathrm{Aut}(K)\rvert$ ($6\lvert\mathrm{Aut}(K)\rvert$ in characteristic two), which suffices |
| ${}^2A_n(q^2)$ (unitary) | done ([`CFSGTwistedAUnitaryGoodSylowReduction`](SymmetricSubgroupAsymptotics/CFSGTwistedAUnitaryGoodSylowReduction.lean)) | done ([`CFSGUnitaryAdmissibleIndexSquare`](SymmetricSubgroupAsymptotics/CFSGUnitaryAdmissibleIndexSquare.lean)) | done: $\lvert\mathrm{Out}\rvert\le2(n+1)f$ ([`CFSGUnitaryCompleteOuterBudget`](SymmetricSubgroupAsymptotics/CFSGUnitaryCompleteOuterBudget.lean)) |
| ${}^2D_n(q^2)$ | done ([`CFSGTwistedDRelativeGoodSylow`](SymmetricSubgroupAsymptotics/CFSGTwistedDRelativeGoodSylow.lean)) | done ([`CFSGTwistedDIndexSquare`](SymmetricSubgroupAsymptotics/CFSGTwistedDIndexSquare.lean)) | done: $\lvert\mathrm{Out}\rvert\le8f$, and $4f$ in characteristic two ([`CFSGTwistedDOuterBudget`](SymmetricSubgroupAsymptotics/CFSGTwistedDOuterBudget.lean)) |
| ${}^3D_4(q^3)$ | done ([`CFSGTrialityGeckGoodSylow`](SymmetricSubgroupAsymptotics/CFSGTrialityGeckGoodSylow.lean)) | done ([`CFSGTrialityGeckOriginalIndexSquare`](SymmetricSubgroupAsymptotics/CFSGTrialityGeckOriginalIndexSquare.lean)) | done: $3f$ ([`CFSGTrialityCompleteOuterBudget`](SymmetricSubgroupAsymptotics/CFSGTrialityCompleteOuterBudget.lean)) |
| $G_2(q)$ | done ([`CFSGGTwoGoodSylowReduction`](SymmetricSubgroupAsymptotics/CFSGGTwoGoodSylowReduction.lean)) | done ([`CFSGGTwoOriginalIndexSquare`](SymmetricSubgroupAsymptotics/CFSGGTwoOriginalIndexSquare.lean)) | done: $2f$ ([`CFSGGTwoD4GeckOriginalOuterBound`](SymmetricSubgroupAsymptotics/CFSGGTwoD4GeckOriginalOuterBound.lean)) |
| $F_4(q)$ | done ([`CFSGFFourOriginalGoodSylow`](SymmetricSubgroupAsymptotics/CFSGFFourOriginalGoodSylow.lean)) | done ([`CFSGFFourE6OriginalIndexSquare`](SymmetricSubgroupAsymptotics/CFSGFFourE6OriginalIndexSquare.lean)) | done: $2f$ ([`CFSGFFourCompleteOuterBudget`](SymmetricSubgroupAsymptotics/CFSGFFourCompleteOuterBudget.lean)) |
| $E_6(q)$, $E_7(q)$, $E_8(q)$ | done ([`CFSGExceptionalGoodSylowReduction`](SymmetricSubgroupAsymptotics/CFSGExceptionalGoodSylowReduction.lean)) | done ([`CFSGExceptionalIndexSquare`](SymmetricSubgroupAsymptotics/CFSGExceptionalIndexSquare.lean)) | done: $6$, $2$ and $1$ times $\lvert\mathrm{Aut}(K)\rvert$ ([`CFSGExceptionalOuterBudget`](SymmetricSubgroupAsymptotics/CFSGExceptionalOuterBudget.lean)) |
| ${}^2E_6(q^2)$ | done ([`CFSGTwistedE6OriginalGoodSylow`](SymmetricSubgroupAsymptotics/CFSGTwistedE6OriginalGoodSylow.lean)) | done ([`CFSGTwistedE6GeckOriginalIndexSquare`](SymmetricSubgroupAsymptotics/CFSGTwistedE6GeckOriginalIndexSquare.lean)) | done: $6f$ ([`CFSGTwistedE6CompleteOuterBudget`](SymmetricSubgroupAsymptotics/CFSGTwistedE6CompleteOuterBudget.lean)) |
| Ree ${}^2G_2(3^{2m+1})$ | done ([`CFSGReeGTwoOriginalGoodSylow`](SymmetricSubgroupAsymptotics/CFSGReeGTwoOriginalGoodSylow.lean)) | done ([`CFSGReeGTwoOriginalIndexSquare`](SymmetricSubgroupAsymptotics/CFSGReeGTwoOriginalIndexSquare.lean)) | done: $2(2m+1)$ ([`CFSGReeGTwoCompleteOuterBudget`](SymmetricSubgroupAsymptotics/CFSGReeGTwoCompleteOuterBudget.lean)) |
| Ree ${}^2F_4(2^{2m+1})$ | done ([`CFSGReeFFourOriginalGoodSylow`](SymmetricSubgroupAsymptotics/CFSGReeFFourOriginalGoodSylow.lean)) | done ([`CFSGReeFFourOriginalIndexSquare`](SymmetricSubgroupAsymptotics/CFSGReeFFourOriginalIndexSquare.lean)) | done ([`CFSGReeFFourCompleteSufficientSimpleIndex`](SymmetricSubgroupAsymptotics/CFSGReeFFourCompleteSufficientSimpleIndex.lean)) |
| Tits group | done | done ([`CFSGTitsOriginalIndexSquare`](SymmetricSubgroupAsymptotics/CFSGTitsOriginalIndexSquare.lean)) | done ([`CFSGTitsCompleteOuterBudget`](SymmetricSubgroupAsymptotics/CFSGTitsCompleteOuterBudget.lean)) |
| $M_{11}$, $M_{12}$, $M_{22}$, $M_{23}$, $M_{24}$ | done | done | done; for example $\lvert\mathrm{Out}(M_{23})\rvert\le4$ and $\lvert\mathrm{Out}(M_{24})\rvert\le2$ ([`CFSGMathieuTwentyThreeOuterComplete`](SymmetricSubgroupAsymptotics/CFSGMathieuTwentyThreeOuterComplete.lean), [`CFSGMathieuTwentyFourOuterComplete`](SymmetricSubgroupAsymptotics/CFSGMathieuTwentyFourOuterComplete.lean)) |
| $J_1$, $J_2$, $Ru$, $Suz$, $O'N$, $Fi_{22}$, $Fi_{23}$, $Fi_{24}'$, $B$ | done (for example [`CFSGJankoTwoDihedralBinaryGoodSylow`](SymmetricSubgroupAsymptotics/CFSGJankoTwoDihedralBinaryGoodSylow.lean), [`CFSGRuBinaryPowerGoodSylow`](SymmetricSubgroupAsymptotics/CFSGRuBinaryPowerGoodSylow.lean)) | open | open |
| $J_3$, $J_4$, $Co_1$, $Co_2$, $Co_3$, $HS$, $McL$, $He$, $HN$, $Ly$, $Th$, $M$ | open | open | open |

The index bounds for the classical groups come from explicit lower and upper
bounds for $\ell$: for example $q^{r-1}\le\ell$, $\ell(q-1)\le q^{2r}-1$ for
$D_r(q)$, and $q\le\ell$, $\ell(q-1)\le q^{2r+1}-1$ for $B_r(q)$ with $q$
odd. The outer-automorphism bounds come from reconstructing the natural
geometry (the singular points and subspaces of the polar space, or the root
subgroups) from the abstract group, so that every automorphism is induced by
a semilinear map; no theorem on automorphisms of groups of Lie type is
assumed. For the Mathieu groups, the bounds come from finite computations
checked in Lean on permutation models; some of these are adapted from
KitaKen1/finite-simple-groups-lean under the Apache licence, as recorded in
the files `m11-certificates.json` to `m24-certificates.json` of
[provenance/CFSG/](../provenance/CFSG/).

**Comparison with another formalization.**
[AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) is a Lean formalization
of the classification, on Lean 4.35.0-rc3. Its conclusion is a different list
of concrete groups from the one in the statement used here, and proofs cannot
be imported from one Lean version to the other. Some of the maps between the
two lists of groups are checked in the newer version; none has been combined
with the theorem above.
[CFSG_COMPATIBILITY.md](../provenance/CFSG_COMPATIBILITY.md) records what is
checked and the code taken from that project and its dependencies under the
Apache licence.

**Other results of the optional part.**

* *Even order.* Every nonabelian simple group in the statement of the
  classification is proved to have even order. Hence the classification
  implies that every group of odd order is soluble
  (`odd_order_solvable_of_cfsg` in
  [`CFSGOddOrderSolvabilityComplete`](SymmetricSubgroupAsymptotics/CFSGOddOrderSolvabilityComplete.lean);
  for the families of Lie type see for example [`CFSGSerreEvenOrderRefinement`](SymmetricSubgroupAsymptotics/CFSGSerreEvenOrderRefinement.lean),
  [`CFSGSymplecticEvenOrderRefinement`](SymmetricSubgroupAsymptotics/CFSGSymplecticEvenOrderRefinement.lean),
  [`CFSGExceptionalGeckEvenOrderRefinement`](SymmetricSubgroupAsymptotics/CFSGExceptionalGeckEvenOrderRefinement.lean),
  [`CFSGFFourEvenOrderRefinement`](SymmetricSubgroupAsymptotics/CFSGFFourEvenOrderRefinement.lean),
  [`CFSGTwistedE6EvenOrderRefinement`](SymmetricSubgroupAsymptotics/CFSGTwistedE6EvenOrderRefinement.lean)).
* *Generation by two elements.* Proved for the families $A$, $B$, $C$, $D$
  and Suzuki (for example
  [`CFSGTypeAModelGeneration`](SymmetricSubgroupAsymptotics/CFSGTypeAModelGeneration.lean),
  [`CFSGSymplecticGenerationReduction`](SymmetricSubgroupAsymptotics/CFSGSymplecticGenerationReduction.lean),
  [`CFSGOrthogonalDGenerationReduction`](SymmetricSubgroupAsymptotics/CFSGOrthogonalDGenerationReduction.lean),
  [`CFSGOrthogonalBGenerationReduction`](SymmetricSubgroupAsymptotics/CFSGOrthogonalBGenerationReduction.lean)),
  for 20 of the 26 sporadic groups, and partly for $E_6$. The final theorems
  no longer need this.
* *Orders.* The order of the symplectic group,
  $q^{n^2}\prod_{i=1}^n(q^{2i}-1)$, is proved by counting hyperbolic pairs
  ([`CFSGSymplecticCardinality`](SymmetricSubgroupAsymptotics/CFSGSymplecticCardinality.lean)),
  and so is the order of the Suzuki groups. The group generated by the
  elementary symplectic matrices is shown to be the whole symplectic group
  ([`CFSGSymplecticFullGroup`](SymmetricSubgroupAsymptotics/CFSGSymplecticFullGroup.lean)).
* *Models.* The groups of Lie type are constructed from Chevalley bases
  (integral lattices with divided powers, in the modules starting
  `CFSGSerre`), and the exceptional groups from the matrices of Geck
  (`CFSGExceptionalGeck…`, `CFSGNormTwo…`). These modules prove the relations
  needed, root by root, in every characteristic.
* *Bounds for primitive groups without the classification.* Every composition
  series of a finite group has length at most $\log|G|$; a primitive group of
  degree $n$ has composition length at most $L^2+3L$ and its normal subgroups
  need at most $L^2+4L$ generators, where $L=\log n$, the second using
  two-generation of simple groups
  ([`CFSGCompositionLengthCardinality`](SymmetricSubgroupAsymptotics/CFSGCompositionLengthCardinality.lean),
  [`CFSGPrimitiveCoarseDegreeBounds`](SymmetricSubgroupAsymptotics/CFSGPrimitiveCoarseDegreeBounds.lean),
  [`CFSGPrimitiveSublinearBounds`](SymmetricSubgroupAsymptotics/CFSGPrimitiveSublinearBounds.lean)).
  These are weaker than the published bounds and are not used by the final
  theorems.

Despite their names, about 1,300 of the roughly 6,000 modules whose names
start with `CFSG` are imported by the final theorems, for example
`CFSGSolubleOrbitFinal` and `CFSGSufficientAffineConsumerOrderAssembly`; the
others belong to the work described here. The docstrings of the modules
describe each step. The family-by-family progress changes frequently; the
table above is a snapshot.
