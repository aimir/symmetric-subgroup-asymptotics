import SymmetricSubgroupAsymptotics.Assembly.AxiomCFSGTargets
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
section

/-!
# Erdős problem 1162 from the classification of finite simple groups

`erdos_1162_of_cfsg_alone`, at the end of this file, proves the statement `erdos_1162` of
google-deepmind/formal-conjectures, commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with the
answer `M_n` (`Erdos1162.erdos_1162.answer`), from `TauCeti.ClassificationStatement`, the statement
proved by the pinned AxiomMath/CFSG repository.

The sections go in steps. This first one deduces the statement from T1 by
`Erdos1162.erdos_1162_of_T1`, and T1 from the classification and the four inputs of
`T1_of_cfsg_and_four_inputs`. Each later section proves some of these inputs and states the result
with fewer hypotheses.
-/

set_option autoImplicit false

noncomputable section

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

open CFSGReduction Filter Asymptotics

/-- The statement `erdos_1162` of formal-conjectures, with the answer `M_n`, from CFSG
and the four remaining inputs of `T1_of_cfsg_and_four_inputs`. -/
theorem erdos_1162_of_cfsg_and_four_inputs
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (lit : PreE7CharacterPublishedInputs)
    (hExceptionalOrbits : TraceyCorollaryThreeTwelveRawInput)
    (remainingNormalizerPairs : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterJankoTwoDihedral i →
        ∃ p, SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime i.Model p)
    (remainingSimpleIndex : NativeExtendedCatalogueLMMNumericalCallback) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  Erdos1162.erdos_1162_of_T1
    (T1_of_cfsg_and_four_inputs hCFSG lit hExceptionalOrbits remainingNormalizerPairs
      remainingSimpleIndex)

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end

end

section

/-! The Erdős 1162 corollary with its two sporadic-group hypotheses written as explicit lists.

This restates `erdos_1162_of_cfsg_and_four_inputs`. The normalizer-pair hypothesis names its
twelve sporadic groups, and the least-index hypothesis names its twenty-one. The sections below
shorten these lists by proving the hypotheses for individual groups. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open CFSGReduction Filter Asymptotics SporadicHypotheses

theorem erdos_1162_of_cfsg_and_sporadic_lists
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (lit : PreE7CharacterPublishedInputs)
    (hExceptionalOrbits : TraceyCorollaryThreeTwelveRawInput)
    (hNormalizer : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl,
      .th, .monster], NormalizerPair s)
    (hIndex : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23,
      .fi24Prime, .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster, .monster],
      IndexBounds s) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  erdos_1162_of_cfsg_and_four_inputs hCFSG lit hExceptionalOrbits
    (normalizer_callback_of_twelve hNormalizer) (simpleIndex_callback_of_twentyOne hIndex)

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end

end

section

/-! Step 1: the normalizer-pair hypothesis holds for Co2, at the prime 23.

The proof is `CoTwoOriginalNormalizerPrime.prime_twentyThree`. The normalizer-pair list drops
from twelve groups to eleven; the least-index list is unchanged. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicHypotheses

theorem normalizerPair_co2 : NormalizerPair .co2 := by
  intro _ _ _
  letI : IsSimpleGroup CFSG.Models.Presentations.Co2.Model :=
    inferInstanceAs (IsSimpleGroup ((CFSG.Index.sporadic .co2).Model))
  exact ⟨23, CoTwoOriginalNormalizerPrime.prime_twentyThree⟩

end SymmetricSubgroupAsymptotics.SporadicHypotheses

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open CFSGReduction Filter Asymptotics SporadicHypotheses

theorem erdos_1162_of_cfsg_and_sporadic_lists_after_co2
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (lit : PreE7CharacterPublishedInputs)
    (hExceptionalOrbits : TraceyCorollaryThreeTwelveRawInput)
    (hNormalizer : ∀ s ∈ [CFSG.Sporadic.co1, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl,
      .th, .monster], NormalizerPair s)
    (hIndex : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23,
      .fi24Prime, .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster, .monster],
      IndexBounds s) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  erdos_1162_of_cfsg_and_sporadic_lists hCFSG lit hExceptionalOrbits
    (forall_mem_of_split (A := [.co2]) (by decide)
      (forall_mem_cons_of normalizerPair_co2 (forall_mem_nil _)) hNormalizer)
    hIndex

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end

end

section

/-! The Erdős 1162 corollary in list form (`Erdos1162AxiomCFSGLists`) with Tracey's Corollary 3.12
replaced by the head bound that is deduced from it, `TraceyBinaryExceptionalThreeInput`. The proofs of
`NativeExtendedCatalogueT1Internal.of_internal_catalogue`, `T1_of_cfsg_and_four_inputs`,
`erdos_1162_of_cfsg_and_four_inputs` and `erdos_1162_of_cfsg_and_sporadic_lists` are repeated with
the new hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueT1Internal
open CFSGReduction Non2UnipotentPrefixFiniteMenu

theorem of_internal_catalogue_exceptional
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (lit : PreE7CharacterPublishedInputs)
    (hExceptional : TraceyBinaryExceptionalThreeInput)
    (remainingNormalizerPairs : ∀ (i : CFSG.Index) [Finite i.Model] [IsSimpleGroup i.Model],
      ¬IsMulCommutative i.Model → RemainingGoodSylowIndexAfterJankoTwoDihedral i →
        ∃ p, SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime i.Model p)
    (remainingSimpleIndex : NativeExtendedCatalogueLMMNumericalCallback) : T1 := by
  exact T1_of_published_inputs_exceptional lit
    (NativeExtendedCatalogueSolubleGeneration.aschbacherGuralnick
      hclass remainingNormalizerPairs)
    hExceptional
    (NativeExtendedCatalogueLMM.transitiveCountInput_proved remainingSimpleIndex hclass)
    (NativeExtendedCataloguePermutationGeneratorInputs.coarse remainingSimpleIndex hclass)
    (NativeExtendedCataloguePermutationGeneratorInputs.mcIverNeumann remainingSimpleIndex hclass)
    (NativeExtendedCatalogueSufficientSimpleIndex.sufficientSimpleIndexBounds
      remainingSimpleIndex hclass)

end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueT1Internal

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open CFSGReduction Filter Asymptotics SporadicHypotheses

theorem erdos_1162_of_cfsg_exceptional_and_sporadic_lists
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (lit : PreE7CharacterPublishedInputs)
    (hExceptional : TraceyBinaryExceptionalThreeInput)
    (hNormalizer : ∀ s ∈ [CFSG.Sporadic.co1, .co2, .co3, .he, .hn, .hs, .j3, .j4, .ly, .mcl,
      .th, .monster], NormalizerPair s)
    (hIndex : ∀ s ∈ [CFSG.Sporadic.j1, .j2, .j3, .j4, .co1, .co2, .co3, .fi22, .fi23,
      .fi24Prime, .hs, .mcl, .he, .ru, .suz, .onan, .hn, .ly, .th, .babyMonster, .monster],
      IndexBounds s) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  Erdos1162.erdos_1162_of_T1
    (NativeExtendedCatalogueT1Internal.of_internal_catalogue_exceptional (classification hCFSG) lit
      hExceptional (normalizer_callback_of_twelve hNormalizer)
      (simpleIndex_callback_of_twentyOne hIndex))

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end

end

section

/-! The Erdős 1162 corollary after proving the normalizer-pair hypothesis for Co2, He, Co1, Co3, HN, Ly, J3, HS, J4, McL and the
least-index hypothesis for HS, Ru, Co2, He, J1, McL, J3, Co1, Co3, J2, B, Ly, Fi23, Suz, HN, J4, Fi22, Fi24', O'N.
The Th and Monster entries of both lists follow from the other entries of the same list and the
classification (`SporadicMonsterThFromOthers`). Both lists are then empty.

Tracey's Corollary 3.12 is not assumed: the head bound deduced from it in the previous section is proved in
`TraceyExceptionalThreeSylow` (degree at least 96) and `TraceyExceptionalSmallProved` (24 and 48). -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open CFSGReduction Filter Asymptotics SporadicHypotheses

theorem erdos_1162_of_cfsg_without_traceyo_nan
    (hCFSG : TauCeti.ClassificationStatement.{0})
    (lit : PreE7CharacterPublishedInputs) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  erdos_1162_of_cfsg_exceptional_and_sporadic_lists hCFSG lit
    traceyBinaryExceptionalThree_proved
    (normalizerPairs_with_monster_th hCFSG
      (forall_mem_of_split (A := [.co2, .he, .co1, .co3, .hn, .ly, .j3, .hs, .j4, .mcl]) (L' := []) (by decide)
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
        (forall_mem_nil _))))))))))) (forall_mem_nil _)))
    (indexBounds_with_monster_th hCFSG
      (forall_mem_of_split (A := [.hs, .ru, .co2, .he, .j1, .mcl, .j3, .co1, .co3, .j2, .babyMonster, .ly, .fi23, .suz, .hn, .j4, .fi22, .fi24Prime, .onan]) (L' := []) (by decide)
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
        (forall_mem_nil _)))))))))))))))))))) (forall_mem_nil _)))

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end

end

section

/-! The Erdős 1162 corollary with the classification of finite simple groups as its only hypothesis.

The class bound of Garonzi and Maróti, the last literature hypothesis of `erdos_1162_of_cfsg_without_traceyo_nan`, is proved here from
the classification: `GaronziMarotiAssembly` reduces it to class bounds for single simple groups, and `allData` collects them. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional
open Filter Asymptotics

/-- The class bounds for the Tits group, the sporadic groups, and the native models of `G2(q)` and `F4(q)`. -/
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
theorem garonziMaroti_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) : GaronziMarotiConjugacyClassBound :=
  GaronziMarotiAssembly.garonziMaroti hCFSG garonziMaroti_allData

/-- Erdős problem 1162, from the classification of finite simple groups alone. -/
theorem erdos_1162_of_cfsg_alone (hCFSG : TauCeti.ClassificationStatement.{0}) :
    (fun n : ℕ ↦ (Erdos1162.f n : ℝ)) ~[atTop] Erdos1162.erdos_1162.answer :=
  erdos_1162_of_cfsg_without_traceyo_nan hCFSG ⟨garonziMaroti_of_cfsg hCFSG⟩

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional

end

end
