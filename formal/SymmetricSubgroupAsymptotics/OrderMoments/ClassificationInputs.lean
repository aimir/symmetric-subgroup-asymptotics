import SymmetricSubgroupAsymptotics.Erdos1162
import SymmetricSubgroupAsymptotics.OrderMoments.PreE7OrderAsymptotic
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Assembly.CFSGSufficientPrimitiveComponentExhaustion
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Assembly.CFSGSufficientAffineConsumerOrderAssembly

/-!
# The pre-`E7` inputs from the classification

The sector estimates outside the binary frontier, for the order moments
(`orderMoment_asymptotic_of_preE7Inputs`) and for the class moments, take the same inputs. They
are bundled in `PreE7Inputs`. The inputs are discharged as those of the count
`T1_of_componentExhaustion_marked_of_sufficientHead` are, in `T1_of_globalMarkedMoment_exceptional`,
`T1_of_published_inputs_exceptional` and `T1_of_cfsg`: from the marked moment bound
(`nonempty_preE7Inputs_of_globalMarkedMoment`), from the published inputs
(`nonempty_preE7Inputs_of_published_inputs`), and from the classification of finite simple groups
(`AxiomCFSGConditional.nonempty_preE7Inputs_of_cfsg`). The classification of the primitive
components is built over the weighted source types (`LargeSources`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
open scoped IsMulCommutative

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu PrimitiveAffineImprimitiveBlockTransfer
open MarkedC4 MarkedC4.RDTOriginalWordStructure MarkedC4.RDTNormalFInterface
open MarkedC4.OrdinaryNilpotentGeneration MarkedC4.LargeOrbitOrdinaryGeneration
open MarkedC4.SolubleContainerOrder

/-- The inputs of the sector estimates outside the binary frontier. -/
structure PreE7Inputs where
  lit : PreE7CharacterLiterature
  hgen : PermutationSubgroupGeneratorBound
  hM4 : GlobalMarkedC4MomentBound
  hTracey : TraceyBinaryFormulaInput
  hExceptional : TraceyBinaryExceptionalThreeInput
  hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3)
  hWeight : PrimitiveTernaryThreeTenthsWeightBound
  hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds
  published8 : DegreeEightCanonicalCatalogue.PublishedClassification
  h18 : DegreeEighteenTernaryHeadBound
  hKP : KovacsPraegerAbelianizationBound
  hLMM : LucchiniMenegazzoMorigiTransitiveCountInput
  hOuter : SemisimpleOuterFactorPermutationBound
  D : LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7PrimitiveComponentExhaustionData
  hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))
  hFS : FusariSpigaBinaryNormalSubgroupInput

/-- The order moments from the bundled inputs. -/
theorem orderMoment_asymptotic_of_inputs (s : ℕ) (I : PreE7Inputs) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      |orderMoment s n / weightedBenchmark s n - 1| ≤ A * (2 : ℝ) ^ (-c * (n : ℝ)) :=
  orderMoment_asymptotic_of_preE7Inputs s I.lit I.hgen I.hM4 I.hTracey I.hExceptional I.hChief
    I.hWeight I.hindex I.published8 I.h18 I.hKP I.hLMM I.hOuter I.D I.hcoarse I.hFS

/-- The inputs, from the marked moment bound and the inputs of the count. -/
theorem nonempty_preE7Inputs_of_globalMarkedMoment
    (lit : PreE7CharacterLiterature) (hM4 : GlobalMarkedC4MomentBound)
    (hZmud : ZmudFaithfulCharacterTupleInput)
    (hodd : MarkedC4.OrdinarySubgroupUpper.PublishedTheoremOneUpper)
    (hExceptional : TraceyBinaryExceptionalThreeInput)
    (hSimpleIndex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hMN : McIverNeumannPermutationGeneratorBound)
    (publishedSix : PublishedDegreeSixThreeByTwoAffineClassification)
    (published8 : DegreeEightCanonicalCatalogue.PublishedClassification)
    (publishedThree : PublishedDegreeTwoThreePairRepresentativeClassification) :
    Nonempty PreE7Inputs := by
  have hgen := permutationSubgroupGeneratorBound_of_mcIverNeumann hMN
  have hWeight := primitiveTernaryThreeTenthsWeightBound_of_sufficientOrder hSimpleIndex
  have h18 :=
    degreeEighteenTernaryHeadBound_of_actual_small_heads_of_sufficientHead hSimpleIndex published8
  have publishedPairs := FourPairCanonicalClassification.classification hZmud published8
  have hAut := finiteSimpleAutomorphismSquareBound_of_sufficient hSimpleIndex
  have hOuter := semisimpleOuterFactorPermutationBound_of_autSquare hAut
  exact ⟨{
    lit := lit
    hgen := hgen
    hM4 := hM4
    hTracey := hTraceyRefined.binaryFormula
    hExceptional := hExceptional
    hChief := primitiveTernaryChiefWeightBound_of_sufficientOrder hSimpleIndex
    hWeight := hWeight
    hindex := hSimpleIndex
    published8 := published8
    h18 := h18
    hKP := lit.kovacsPraeger
    hLMM := hLMM
    hOuter := hOuter
    D := LargeSources.Non2UnipotentPrefixFiniteMenu.primitiveComponentExhaustion_of_sufficient
      published8 hSimpleIndex hZmud lit hOuter
      (LargeSources.Non2UnipotentPrefixFiniteMenu.ActualAffineSources.consumerData_of_sufficient_order_of_autSquare
        hSimpleIndex hZmud lit hgen CliffordRawRestriction.proved.toHomogeneousRestriction
        lit.kovacsPraeger hMN hTraceyRefined.affineHalf hTraceyRefined.affine hTraceyRefined
        hTraceyPerm hAut publishedSix publishedPairs publishedThree published8)
    hcoarse := fusionCoarseEstimate_of_published_theorem_one hodd
    hFS := fusariSpigaBinaryNormalSubgroup }⟩

/-- The inputs, from the published inputs of the count. -/
theorem nonempty_preE7Inputs_of_published_inputs
    (lit : PreE7CharacterPublishedInputs)
    (hAG : PublishedAschbacherGuralnickSolubleGeneration)
    (hExceptional : TraceyBinaryExceptionalThreeInput)
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hMN : McIverNeumannPermutationGeneratorBound)
    (hSimpleIndex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds) :
    Nonempty PreE7Inputs := by
  have hodd := CFSGReduction.ordinarySubgroupUpper_of_soluble_generation hAG
  have published8 := S8TransitiveCanonicalCoverage.publishedClassification
  let fullLit := lit.toLiterature
  have hTraceyRefined := traceyRefinedInducedModuleInput_proved
  have hZmud := zmudFaithfulCharacterTupleInput_proved
  have rdt46 := RDTBoundedFactorEpimorphismProof.rdtTheorem46BinaryInput_proved
  have hderived := publishedDerivedNormalQuarterBinary_proved
  have h53 := publishedProposition53Binary_proved
  have h55 := publishedTheorem55Binary_of_proposition53 h53
  have h57 := publishedTheorem57Binary_proved
  have publishedSix :=
    DegreeSixThreeByTwoClassificationProof.publishedDegreeSixThreeByTwoAffineClassification
  have publishedThree := DegreeSixThreePairClassificationProof.representativeClassification
  have h8 := RDTDegreeEightExceptionalProof.publishedDegreeEightExceptional
  have h62 := CFSGSolubleOrbitConsequences.publishedProposition62_proved
  have hM4 := CFSGConstructedContainersGlobal.marked_bound
    fullLit.kovacsPraeger fullLit.kovacsPraegerBinary h55 h53 h57 h8 hderived
    rdt46 hodd h62 hAG
  exact nonempty_preE7Inputs_of_globalMarkedMoment fullLit hM4 hZmud hodd
    hExceptional hSimpleIndex hLMM
    hTraceyRefined hTraceyPerm hMN publishedSix published8 publishedThree

end SymmetricSubgroupAsymptotics.OrderMoments

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

open CFSGReduction Non2UnipotentPrefixFiniteMenu SporadicHypotheses

/-- The inputs of the sector estimates outside the binary frontier, from the classification of
finite simple groups. -/
theorem nonempty_preE7Inputs_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    Nonempty OrderMoments.PreE7Inputs := by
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
  exact OrderMoments.nonempty_preE7Inputs_of_published_inputs
    ⟨garonziMaroti_of_cfsg hCFSG⟩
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
