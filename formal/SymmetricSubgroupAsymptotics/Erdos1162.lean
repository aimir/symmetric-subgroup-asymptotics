import SymmetricSubgroupAsymptotics.Assembly.AxiomCFSGConditional
import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueLMM
import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCataloguePermutationGeneratorInputs
import SymmetricSubgroupAsymptotics.Erdos1162Statement
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicHypothesisLists
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoOriginalNormalizerPrime
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGPublishedTargetsExceptional
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyExceptionalThreeSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyExceptionalSmallProved
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactBabyMonsterIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactCoOneIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactCoOneNormalizer
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactCoThreeIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactCoThreeNormalizer
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactCoTwoIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactFiTwentyFourIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactFiTwentyThreeIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactFiTwentyTwoIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactHNIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactHNNormalizer
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactHSIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactHSNormalizer
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactHeIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactHeNormalizer
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactJFourIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactJFourMcLNormalizer
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactJOneIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactJThreeIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactJThreeNormalizer
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactJTwoIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactLyIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactLyNormalizer
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactMcLIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactONanIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactRuIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicFactSuzIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicMonsterThFromOthers
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.GaronziMarotiAssembly
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicDataSmall
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicDataMiddle
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicDataFischer
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicDataConway
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataBabyMonster
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataMonster
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataThompson
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SimpleDataNativeLie
import SymmetricSubgroupAsymptotics.GroupTheory.AlmostAllSubgroupsCritical
import SymmetricSubgroupAsymptotics.Analysis.SubgroupCountLogarithm
import SymmetricSubgroupAsymptotics.GroupTheory.CriticalSubgroupStructure
import SymmetricSubgroupAsymptotics.GroupTheory.OddCriticalStructure
import SymmetricSubgroupAsymptotics.GroupTheory.SubgroupConjugacyClassCount
import SymmetricSubgroupAsymptotics.GroupTheory.OrbitOfLengthEight
import SymmetricSubgroupAsymptotics.GroupTheory.OddNilpotentProbability
import SymmetricSubgroupAsymptotics.GroupTheory.OrderStatistics
import SymmetricSubgroupAsymptotics.GroupTheory.OrderLimitLaw
import SymmetricSubgroupAsymptotics.GroupTheory.StructureStatistics

/-!
# The main theorems from the classification of finite simple groups

`T1_of_cfsg` proves T1 from `TauCeti.ClassificationStatement`, the statement of the classification
proved by the pinned AxiomMath/CFSG repository. T1 says that the number `s_n` of subgroups of `S_n`
is `(1 + O(2^{-cn})) · exactBenchmark n`. The other theorems of this file follow from it:

- `allTargets_of_cfsg`: T1, T2 and T3.
- `noncriticalSubgroupCount_le_of_cfsg`: all but an `O(2^{-cn})` fraction of the subgroups of
  `S_n` are critical.
- `logb_subgroupCount_of_cfsg`: `log₂ s_n = n²/16 + (7/8) n log₂ n + O(n)`.
- `card_orbit_gt_eight_le_of_cfsg`: all but an `O(2^{-cn})` fraction of the subgroups of `S_n`
  have all orbits of length at most 8.
- `card_no_orbit_eight_le_of_cfsg`: all but an `O(2^{-cn})` fraction of the subgroups of `S_n`
  have an orbit of length 8.
- `card_not_isPGroup_two_le_of_cfsg`: for even `n`, all but an `O(2^{-cn})` fraction of the
  subgroups of `S_n` are 2-groups.
- `card_not_isPGroup_two_or_nilpotent_le_of_cfsg`: all but an `O(2^{-cn})` fraction of the
  subgroups of `S_n` are 2-groups or have a nilpotent normal subgroup of index 2.
- `card_not_isPGroup_two_or_inversionSemidirect_le_of_cfsg`: all but an `O(2^{-cn})` fraction of
  the subgroups of `S_n` are 2-groups or semidirect products `A ⋊ P` of a normal subgroup `A` of
  order 3 and a 2-group `P`, in which some element of `P` inverts `A`. Such a semidirect product is
  not nilpotent (`IsInversionSemidirect.not_isNilpotent`), so almost all subgroups of `S_n` that
  are not nilpotent are such semidirect products.
- `nilpotent_probability_odd_of_cfsg`: for odd `n`, a subgroup of `S_n` is nilpotent with
  probability `6 (48n)^{-1/4} (1 + O(n^{-1/4}))`.
- `orderLogMean_even_of_cfsg`, `orderLogMean_odd_of_cfsg`: the mean of `log₂ |H|` over the
  subgroups `H` of `S_n` is `3n/8 + √(n/12) - (48n)^{1/4}/8 + γ_n + O(n^{-1/4})`, where
  `γ_n = -2/3` for even `n` and `γ_n = log₂ 3 - 31/24` for odd `n`.
- `orderLogVariance_of_cfsg`: the variance of `log₂ |H|` is `√(n/12) + O(n^{1/4})`.
- `orderLogLimitLaw_of_cfsg`: `(log₂ |H| - E[log₂ |H|]) / (n/12)^{1/4}` converges in distribution
  to a standard normal variable.
- `card_not_isCentralFrattiniTwoGroup_le_of_cfsg`: for even `n`, all but an `O(2^{-cn})` fraction
  of the subgroups `H` of `S_n` are 2-groups of exponent 4 and nilpotency class 2 whose derived
  subgroup, Frattini subgroup and center are equal, with `|H| = 2^{d_2(H)} |Z(H)|`. Here `d_2(H)`
  is the rank of the largest elementary abelian 2-group that is a quotient of `H`.
- `binaryQuotientRankMean_even_of_cfsg`, `centerLogMean_even_of_cfsg`: for even `n`, the mean of
  `d_2(H)` is `n/4 + O(2^{-cn})`, and the mean of `log₂ |Z(H)|` is
  `n/8 + √(n/12) - (48n)^{1/4}/8 - 2/3 + O(n^{-1/4})`.
- `logb_subgroupConjClassCount_ge_of_cfsg`: the number of conjugacy classes of subgroups of `S_n`
  is at least `2^{n²/16 - (1/8) n log₂ n - O(n)}`.
- `erdos_1162_of_cfsg_alone`: the statement `erdos_1162` of google-deepmind/formal-conjectures,
  commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with the answer `M_n`
  (`Erdos1162.erdos_1162.answer`).

`Erdos1162Unconditional.lean` applies them to AxiomMath's proof of the classification.
-/

set_option autoImplicit false

noncomputable section

namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

/-- Co2 satisfies the normalizer-pair property, at the prime 23. -/
theorem normalizerPair_co2 : NormalizerPair .co2 := by
  intro _ _ _
  letI : IsSimpleGroup CFSG.Models.Presentations.Co2.Model :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .co2).Model))
  exact ⟨23, CoTwoOriginalNormalizerPrime.prime_twentyThree⟩

end SymmetricSubgroupAsymptotics.SporadicHypotheses

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

/-- The class bounds for the Tits group, the sporadic groups, and the native models of `G2(q)`
and `F4(q)`. -/
theorem garonziMaroti_allData : GaronziMarotiAssembly.AllData where
  tits := SporadicDataSmall.tits_data
  m22Old := SporadicDataSmall.m22_data
  m23Old := SporadicDataSmall.m23_data
  m24Old := SporadicDataSmall.m24_data
  j1Old := SporadicDataSmall.j1_data
  j2Old := SporadicDataSmall.j2_data
  j3Old := SporadicDataSmall.j3_data
  j4Old := SporadicDataFischer.j4_data
  co1Old := SporadicDataConway.co1_data
  co2Old := SporadicDataConway.co2_data
  co3Old := SporadicDataMiddle.co3_data
  fi22Old := SporadicDataFischer.fi22_data
  fi23Old := SporadicDataFischer.fi23_data
  fi24PrimeOld := SporadicDataFischer.fi24Prime_data
  hsOld := SporadicDataSmall.hs_data
  mclOld := SporadicDataMiddle.mcl_data
  heOld := SporadicDataSmall.he_data
  ruOld := SporadicDataSmall.ru_data
  suzOld := SporadicDataSmall.suz_data
  onanOld := SporadicDataMiddle.onan_data
  hnOld := SporadicDataMiddle.hn_data
  lyOld := SporadicDataMiddle.ly_data
  babyMonsterOld := @fun hf hs hn => @BoundedDataBabyMonster.baby hf hs hn
  monster := @fun hf hs hn => @BoundedDataMonster.derived hf hs hn
  finite := @fun j hf hs hn => by
    cases j with
    | j2 => exact @BoundedDataJankoTwo.of_native _ _ hf hs hn (MulEquiv.refl _)
    | ru => exact @BoundedDataRudvalis.of_native _ _ hf hs hn (MulEquiv.refl _)
    | th => exact @BoundedDataThompson.of_equiv _ _ hf hs hn CFSG.Sporadic.Th.thEquivJ.symm
  g2 := @fun q hv hf hs hn => @SimpleDataNativeLie.g2 q hv hf hs hn
  f4 := @fun q hv hf hs hn => @SimpleDataNativeLie.f4 q hv hf hs hn

/-- The class bound of Garonzi and Maróti, from the classification. -/
theorem garonziMaroti_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    GaronziMarotiConjugacyClassBound :=
  GaronziMarotiAssembly.garonziMaroti hCFSG garonziMaroti_allData

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end

section

/-! T1 from the classification. The sporadic groups enter through two lists: the normalizer-pair
property for twelve sporadic groups and the least-index bounds for twenty-one. Each list is proved
group by group, except for Th and the Monster, which follow from the other groups of the same list
and the classification (`SporadicMonsterThFromOthers`). The head bound for exceptional groups of
Lie type is `traceyBinaryExceptionalThree_proved`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false

noncomputable section

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

open CFSGReduction Non2UnipotentPrefixFiniteMenu SporadicHypotheses

/-- T1 from the classification of finite simple groups. -/
theorem T1_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) : T1 := by
  have hNormalizer := normalizerPairs_with_monster_th hCFSG
    (forall_mem_of_split (A := [.co2, .he, .co1, .co3, .hn, .ly, .j3, .hs, .j4, .mcl]) (L' := [])
      (by decide)
      (forall_mem_cons_of normalizerPair_co2
        (forall_mem_cons_of normalizerPair_he
        (forall_mem_cons_of normalizerPair_co1
        (forall_mem_cons_of normalizerPair_co3
        (forall_mem_cons_of normalizerPair_hn
        (forall_mem_cons_of normalizerPair_ly
        (forall_mem_cons_of normalizerPair_j3
        (forall_mem_cons_of normalizerPair_hs
        (forall_mem_cons_of normalizerPair_j4
        (forall_mem_cons_of normalizerPair_mcl
        (forall_mem_nil _))))))))))) (forall_mem_nil _))
  have hIndex := indexBounds_with_monster_th hCFSG
    (forall_mem_of_split (A := [.hs, .ru, .co2, .he, .j1, .mcl, .j3, .co1, .co3, .j2,
        .babyMonster, .ly, .fi23, .suz, .hn, .j4, .fi22, .fi24Prime, .onan]) (L' := [])
      (by decide)
      (forall_mem_cons_of indexBounds_hs
        (forall_mem_cons_of indexBounds_ru
        (forall_mem_cons_of indexBounds_co2
        (forall_mem_cons_of indexBounds_he
        (forall_mem_cons_of indexBounds_j1
        (forall_mem_cons_of indexBounds_mcl
        (forall_mem_cons_of indexBounds_j3
        (forall_mem_cons_of indexBounds_co1
        (forall_mem_cons_of indexBounds_co3
        (forall_mem_cons_of indexBounds_j2
        (forall_mem_cons_of indexBounds_babyMonster
        (forall_mem_cons_of indexBounds_ly
        (forall_mem_cons_of indexBounds_fi23
        (forall_mem_cons_of indexBounds_suz
        (forall_mem_cons_of indexBounds_hn
        (forall_mem_cons_of indexBounds_j4
        (forall_mem_cons_of indexBounds_fi22
        (forall_mem_cons_of indexBounds_fi24Prime
        (forall_mem_cons_of indexBounds_onan
        (forall_mem_nil _)))))))))))))))))))) (forall_mem_nil _))
  have hclass := classification hCFSG
  have remainingNormalizerPairs := normalizer_callback_of_twelve hNormalizer
  have remainingSimpleIndex := simpleIndex_callback_of_twentyOne hIndex
  exact T1_of_published_inputs_exceptional ⟨garonziMaroti_of_cfsg hCFSG⟩
    (NativeExtendedCatalogueSolubleGeneration.aschbacherGuralnick
      hclass remainingNormalizerPairs)
    traceyBinaryExceptionalThree_proved
    (NativeExtendedCatalogueLMM.transitiveCountInput_proved remainingSimpleIndex hclass)
    (NativeExtendedCataloguePermutationGeneratorInputs.coarse remainingSimpleIndex hclass)
    (NativeExtendedCataloguePermutationGeneratorInputs.mcIverNeumann remainingSimpleIndex hclass)
    (NativeExtendedCatalogueSufficientSimpleIndex.sufficientSimpleIndexBounds
      remainingSimpleIndex hclass)

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end

end

section

/-! The consequences of T1, from the classification. -/

set_option autoImplicit false

noncomputable section

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

open Filter Asymptotics

/-- T1, T2 and T3 from the classification of finite simple groups. -/
theorem allTargets_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) : AllTargets :=
  allTargets_iff_T1.mpr (T1_of_cfsg hCFSG)

/-- All but an `O(2^{-cn})` fraction of the subgroups of `S_n` are critical, from the
classification of finite simple groups. -/
theorem noncriticalSubgroupCount_le_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCriticalSubgroup n H} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  noncriticalSubgroupCount_le_of_T1 (T1_of_cfsg hCFSG)

/-- `log₂ s_n = n²/16 + (7/8) n log₂ n + O(n)`, from the classification of finite simple
groups. -/
theorem logb_subgroupCount_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |Real.logb 2 (subgroupCount n) -
          ((n : ℝ) ^ 2 / 16 + 7 / 8 * (n : ℝ) * Real.logb 2 n)| ≤ C * n :=
  logb_subgroupCount_of_T3 (T3_of_T1 (T1_of_cfsg hCFSG))

/-- All but an `O(2^{-cn})` fraction of the subgroups of `S_n` have all orbits of length at most
8, from the classification of finite simple groups. -/
theorem card_orbit_gt_eight_le_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
          ∃ x : Fin n, 8 < (MulAction.orbit H x).ncard} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  card_orbit_gt_eight_le_of_T1 (T1_of_cfsg hCFSG)

/-- All but an `O(2^{-cn})` fraction of the subgroups of `S_n` have an orbit of length 8, from
the classification of finite simple groups. -/
theorem card_no_orbit_eight_le_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
          ¬ ∃ x : Fin n, (MulAction.orbit H x).ncard = 8} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  card_no_orbit_eight_le_of_T1 (T1_of_cfsg hCFSG)

/-- For even `n`, all but an `O(2^{-cn})` fraction of the subgroups of `S_n` are 2-groups, from
the classification of finite simple groups. -/
theorem card_not_isPGroup_two_le_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsPGroup 2 H} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  card_not_isPGroup_two_le_of_T1 (T1_of_cfsg hCFSG)

/-- All but an `O(2^{-cn})` fraction of the subgroups of `S_n` are 2-groups or have a nilpotent
normal subgroup of index 2, from the classification of finite simple groups. -/
theorem card_not_isPGroup_two_or_nilpotent_le_of_cfsg
    (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ (IsPGroup 2 H ∨
          ∃ M : Subgroup H, M.Normal ∧ M.index = 2 ∧ Group.IsNilpotent M)} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  card_not_isPGroup_two_or_nilpotent_le_of_T1 (T1_of_cfsg hCFSG)

/-- All but an `O(2^{-cn})` fraction of the subgroups of `S_n` are 2-groups or semidirect products
`A ⋊ P` of a normal subgroup `A` of order 3 and a 2-group `P`, in which some element of `P` inverts
`A`, from the classification of finite simple groups. -/
theorem card_not_isPGroup_two_or_inversionSemidirect_le_of_cfsg
    (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ (IsPGroup 2 H ∨
          ∃ A P : Subgroup H, A.Normal ∧ Nat.card A = 3 ∧ IsPGroup 2 P ∧ A.IsComplement' P ∧
            ∃ p ∈ P, ∀ a ∈ A, p * a * p⁻¹ = a⁻¹)} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  card_not_isPGroup_two_or_isInversionSemidirect_le_of_T1 (T1_of_cfsg hCFSG)

/-- For odd `n`, a subgroup of `S_n` is nilpotent with probability
`6 (48n)^{-1/4} (1 + O(n^{-1/4}))`, from the classification of finite simple groups. -/
theorem nilpotent_probability_odd_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |(Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) /
          subgroupCount n / (6 * (48 * (n : ℝ)) ^ (-(1 / 4 : ℝ))) - 1| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  nilpotent_probability_odd_of_T1 (T1_of_cfsg hCFSG)

/-- For even `n`, the mean of `log₂ |H|` over the subgroups `H` of `S_n` is
`3n/8 + √(n/12) - (48n)^{1/4}/8 - 2/3 + O(n^{-1/4})`, from the classification of finite simple groups. -/
theorem orderLogMean_even_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card H)) / subgroupCount n -
          (3 * (n : ℝ) / 8 + Real.sqrt ((n : ℝ) / 12) - (48 * (n : ℝ)) ^ (1 / 4 : ℝ) / 8 -
            2 / 3)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  orderLogMean_even_of_T1 (T1_of_cfsg hCFSG)

/-- For odd `n`, the mean of `log₂ |H|` over the subgroups `H` of `S_n` is
`3n/8 + √(n/12) - (48n)^{1/4}/8 + log₂ 3 - 31/24 + O(n^{-1/4})`, from the classification of finite simple groups. -/
theorem orderLogMean_odd_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card H)) / subgroupCount n -
          (3 * (n : ℝ) / 8 + Real.sqrt ((n : ℝ) / 12) - (48 * (n : ℝ)) ^ (1 / 4 : ℝ) / 8 +
            Real.logb 2 3 - 31 / 24)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  orderLogMean_odd_of_T1 (T1_of_cfsg hCFSG)

/-- The variance of `log₂ |H|` over the subgroups `H` of `S_n` is
`√(n/12) + O(n^{1/4})`, from the classification of finite simple groups. -/
theorem orderLogVariance_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (Real.logb 2 (Nat.card H) -
            (∑ᶠ K : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card K)) /
              subgroupCount n) ^ 2) / subgroupCount n - Real.sqrt ((n : ℝ) / 12)| ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) :=
  orderLogVariance_of_T1 (T1_of_cfsg hCFSG)

/-- `(log₂ |H| - E[log₂ |H|]) / (n/12)^{1/4}`, for a uniform random subgroup `H` of `S_n`,
converges in distribution to a standard normal variable, from the classification of finite simple
groups. -/
theorem orderLogLimitLaw_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ μ : ℕ → MeasureTheory.ProbabilityMeasure ℝ,
      (∀ n : ℕ, (μ n : MeasureTheory.Measure ℝ) = (subgroupCount n : ENNReal)⁻¹ •
        MeasureTheory.Measure.sum (fun H : Subgroup (Equiv.Perm (Fin n)) ↦
          MeasureTheory.Measure.dirac ((Real.logb 2 (Nat.card H) -
              (∑ᶠ K : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card K)) /
                subgroupCount n) / ((n : ℝ) / 12) ^ (1 / 4 : ℝ)))) ∧
      Tendsto μ atTop (nhds ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) :=
  orderLogLimitLaw_of_T1 (T1_of_cfsg hCFSG)

/-- For even `n`, all but an `O(2^{-cn})` fraction of the subgroups `H` of `S_n` are 2-groups of
exponent 4 and nilpotency class 2 whose derived subgroup, Frattini subgroup and center are equal,
with `|H| = 2^{d_2(H)} |Z(H)|`, from the classification of finite simple groups. -/
theorem card_not_isCentralFrattiniTwoGroup_le_of_cfsg
    (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ (IsPGroup 2 H ∧ Monoid.exponent H = 4 ∧
          (∃ _ : Group.IsNilpotent H, Group.nilpotencyClass H = 2) ∧
          commutator H = frattini H ∧ frattini H = Subgroup.center H ∧
          Nat.card H = 2 ^ binaryQuotientRank H * Nat.card (Subgroup.center H))} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupCount n :=
  card_not_isCentralFrattiniTwoGroup_le_of_T1 (T1_of_cfsg hCFSG)

/-- For even `n`, the mean of `d_2(H)` over the subgroups `H` of `S_n` is `n/4 + O(2^{-cn})`, from
the classification of finite simple groups. -/
theorem binaryQuotientRankMean_even_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), (binaryQuotientRank H : ℝ)) / subgroupCount n -
          (n : ℝ) / 4| ≤ K * (2 : ℝ) ^ (-c * (n : ℝ)) :=
  binaryQuotientRankMean_even_of_T1 (T1_of_cfsg hCFSG)

/-- For even `n`, the mean of `log₂ |Z(H)|` over the subgroups `H` of `S_n` is
`n/8 + √(n/12) - (48n)^{1/4}/8 - 2/3 + O(n^{-1/4})`, from the classification of finite simple
groups. -/
theorem centerLogMean_even_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin n)), Real.logb 2 (Nat.card (Subgroup.center H))) /
            subgroupCount n -
          ((n : ℝ) / 8 + Real.sqrt ((n : ℝ) / 12) - (48 * (n : ℝ)) ^ (1 / 4 : ℝ) / 8 - 2 / 3)| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
  centerLogMean_even_of_T1 (T1_of_cfsg hCFSG)

/-- The number of conjugacy classes of subgroups of `S_n` is at least
`2^{n²/16 - (1/8) n log₂ n - O(n)}`, from the classification of finite simple groups. -/
theorem logb_subgroupConjClassCount_ge_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ 2 / 16 - 1 / 8 * (n : ℝ) * Real.logb 2 n - C * n ≤
        Real.logb 2 (subgroupConjClassCount n) :=
  logb_subgroupConjClassCount_ge_of_T3 (T3_of_T1 (T1_of_cfsg hCFSG))

/-- Erdős problem 1162, from the classification of finite simple groups. -/
theorem erdos_1162_of_cfsg_alone (hCFSG : TauCeti.ClassificationStatement.{0}) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  Erdos1162.erdos_1162_of_T1 (T1_of_cfsg hCFSG)

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end

end
