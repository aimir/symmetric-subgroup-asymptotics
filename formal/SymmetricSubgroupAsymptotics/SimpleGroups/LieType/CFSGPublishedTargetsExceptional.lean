import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientT1FromActualConsumersDirect
import SymmetricSubgroupAsymptotics.Assembly.SemisimpleOuterFactorAutSquare
import SymmetricSubgroupAsymptotics.Binary.S8TransitiveCanonicalCoverage
import SymmetricSubgroupAsymptotics.Capacity.CharacterLiteratureProvedBinary
import SymmetricSubgroupAsymptotics.Markers.CFSGConstructedContainersGlobal
import SymmetricSubgroupAsymptotics.Markers.CFSGOrdinarySubgroupUpperFromSoluble
import SymmetricSubgroupAsymptotics.Markers.DegreeSixThreeByTwoClassificationProof
import SymmetricSubgroupAsymptotics.Markers.DegreeSixThreePairClassificationProof
import SymmetricSubgroupAsymptotics.Nonbinary.ZmudFaithfulCharacterProof
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGClassicalSufficientSimpleIndexReduction
import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientAffineConsumerOrderAssembly
import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientPrimitiveWeightsOrder

/-! `T1_of_globalMarkedMoment_sufficientSimpleIndex_order` and
`T1_of_six_published_inputs_and_sufficientSimpleIndex` (`CFSGSufficientPublishedTargetsOrder`) with
Tracey's Corollary 3.12 replaced by the head bound that is deduced from it,
`TraceyBinaryExceptionalThreeInput`. The proofs are the original ones. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu
open PrimitiveAffineImprimitiveBlockTransfer

theorem T1_of_globalMarkedMoment_exceptional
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
    (publishedThree : PublishedDegreeTwoThreePairRepresentativeClassification) : T1 := by
  have hgen := permutationSubgroupGeneratorBound_of_mcIverNeumann hMN
  have hWeight := primitiveTernaryThreeTenthsWeightBound_of_sufficientOrder
    hSimpleIndex
  have h18 := degreeEighteenTernaryHeadBound_of_actual_small_heads_of_sufficientHead hSimpleIndex
     published8
  have publishedPairs := FourPairCanonicalClassification.classification hZmud published8
  have hAut := finiteSimpleAutomorphismSquareBound_of_sufficient hSimpleIndex
  have hOuter := semisimpleOuterFactorPermutationBound_of_autSquare hAut
  exact T1_of_componentExhaustion_marked_of_sufficientHead lit hgen hM4 hTraceyRefined.binaryFormula
    hExceptional
    (primitiveTernaryChiefWeightBound_of_sufficientOrder hSimpleIndex)
    hWeight  hSimpleIndex published8 h18 lit.kovacsPraeger hLMM hOuter
    (primitiveComponentExhaustion_of_sufficient published8 hSimpleIndex hZmud lit hOuter
      (ActualAffineSources.consumerData_of_sufficient_order_of_autSquare hSimpleIndex hZmud lit hgen
        CliffordRawRestriction.proved.toHomogeneousRestriction lit.kovacsPraeger
        hMN hTraceyRefined.affineHalf hTraceyRefined.affine
        hTraceyRefined hTraceyPerm hAut
        publishedSix publishedPairs publishedThree published8))
    (fusionCoarseEstimate_of_published_theorem_one hodd) fusariSpigaBinaryNormalSubgroup

end SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu

set_option autoImplicit false
noncomputable section
open scoped IsMulCommutative
namespace SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu
open PrimitiveAffineImprimitiveBlockTransfer
open MarkedC4 MarkedC4.RDTOriginalWordStructure MarkedC4.RDTNormalFInterface
open MarkedC4.OrdinaryNilpotentGeneration MarkedC4.LargeOrbitOrdinaryGeneration
open MarkedC4.SolubleContainerOrder

theorem T1_of_published_inputs_exceptional
    (lit : PreE7CharacterPublishedInputs)
    (hAG : PublishedAschbacherGuralnickSolubleGeneration)
    (hExceptional : TraceyBinaryExceptionalThreeInput)
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hMN : McIverNeumannPermutationGeneratorBound)
    (hSimpleIndex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds) : T1 := by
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
  exact T1_of_globalMarkedMoment_exceptional fullLit hM4 hZmud hodd
    hExceptional hSimpleIndex hLMM
    hTraceyRefined hTraceyPerm hMN publishedSix published8 publishedThree

end SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu
