import SymmetricSubgroupAsymptotics.Markers.CFSGSolubleOrbitFinal
import SymmetricSubgroupAsymptotics.Binary.BinaryAffineSmallCatalogueConstruction
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineFiniteInputFromBinaryCatalogue
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyRefinedInducedModuleProof
import SymmetricSubgroupAsymptotics.Markers.MarkedC4PublishedClosedTargets
import SymmetricSubgroupAsymptotics.GroupTheory.DegreeSixteenCompleteGeometricSource
import SymmetricSubgroupAsymptotics.GroupTheory.CliffordActualRetainedConstituent
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyExceptionalThreeFromRaw
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineCanonicalFiniteLiterature
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawDichotomy
import SymmetricSubgroupAsymptotics.GroupTheory.PermutationGeneratorBoundFromMcIverNeumann
import SymmetricSubgroupAsymptotics.GroupTheory.BurnsideTwoPrimeSolvability
import SymmetricSubgroupAsymptotics.GroupTheory.CliffordRestriction
import SymmetricSubgroupAsymptotics.Binary.BinaryNormalSubgroupBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.ProjectiveThreeSimplicity
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyRefinedInputConsequences
import SymmetricSubgroupAsymptotics.GroupTheory.FaithfulSimpleGeneratorFromTwoGeneration
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.PGLTwoFiveIsomorphism
import SymmetricSubgroupAsymptotics.GroupTheory.DegreeFiveAffineClassificationComplete
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveDegreeNineFromCompositionCatalogue
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveDegreeSixCatalogueClassification
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyPermutationFormulaConsequences
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceySolublePermutationConsequences
import SymmetricSubgroupAsymptotics.Markers.ElementaryDixonOrderBound
import SymmetricSubgroupAsymptotics.Markers.SolubleSubdirectSocleHeight
import SymmetricSubgroupAsymptotics.Markers.DegreeSixThreePairClassificationProof
import SymmetricSubgroupAsymptotics.Markers.DegreeSixThreeByTwoClassificationProof
import SymmetricSubgroupAsymptotics.Capacity.CharacterLiteratureProvedBinary
import SymmetricSubgroupAsymptotics.Binary.RDT.RDTDegreeEightExceptionalProof
import SymmetricSubgroupAsymptotics.Markers.BoundedCoreSubquadraticContainersGlobal
import SymmetricSubgroupAsymptotics.Markers.CFSGConstructedContainersGlobal
import SymmetricSubgroupAsymptotics.GroupTheory.T1CatalogueFromFinitePackage
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineEightyOneFromComposition
import SymmetricSubgroupAsymptotics.Markers.LargeOrbitGeneratorConsequencesFinal
import SymmetricSubgroupAsymptotics.Nonbinary.ZmudFaithfulCharacterProof
import SymmetricSubgroupAsymptotics.Binary.RDT.RDTBoundedFactorEpimorphismProof
import SymmetricSubgroupAsymptotics.Primitive.Affine.SmallAffineCatalogueDegreeEightConsequences
import SymmetricSubgroupAsymptotics.Binary.BinaryDerivedNormalQuarterProof
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawONanScottProof
import SymmetricSubgroupAsymptotics.Binary.BinaryOriginalWordConsequences
import SymmetricSubgroupAsymptotics.Binary.S8TransitiveCanonicalCoverage
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineFiniteInputFromGenericTwentySeven
import SymmetricSubgroupAsymptotics.Markers.ElementaryDixonOrderWithoutCatalogue
import SymmetricSubgroupAsymptotics.Markers.T1FromActualPrimitiveAndTwelveConsumers

/-! Actual primitive consumers replace the stronger unused bounded composition
correspondence. The actual12-point pair source uses its literal top as comparator;
this endpoint retains exactly the other published inputs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu
open PrimitiveAffineImprimitiveBlockTransfer
open MarkedC4 MarkedC4.RDTOriginalWordStructure MarkedC4.RDTNormalFInterface
open MarkedC4.OrdinaryNilpotentGeneration MarkedC4.LargeOrbitOrdinaryGeneration
open MarkedC4.SolubleContainerCount MarkedC4.SolubleContainerOrder

theorem T1_of_published_inputs_actualConsumers
    (lit : PreE7CharacterPublishedInputs)
    (hcomp : PrimitiveCompositionLengthInput)
    (h53 : ActualCaseIITargetStructure.PublishedProposition53Binary)
    (h57 : RDTExcessStructure.PublishedTheorem57Binary)
    (hodd : OrdinarySubgroupUpper.PublishedTheoremOneUpper)
    (hAG : PublishedAschbacherGuralnickSolubleGeneration)
    (hExceptionalOrbits : TraceyCorollaryThreeTwelveRawInput)
    (hPrimitiveGen : PrimitiveNormalGeneratorInput)
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hSimpleGen : FiniteSimpleTwoGeneratorBound)
    (hSimpleIndex : PrimitiveSocleRawStructure.PublishedSimpleIndexBounds)
    (hMN : McIverNeumannPermutationGeneratorBound)
    (published16 : PrimitiveSixteenCanonicalCatalogue.PublishedClassification)
    : T1 := by
  have published8 := S8TransitiveCanonicalCoverage.publishedClassification
  let fullLit := lit.toLiterature
  have hTraceyRefined := traceyRefinedInducedModuleInput_proved
  have hZmud := zmudFaithfulCharacterTupleInput_proved
  have rdt46 := RDTBoundedFactorEpimorphismProof.rdtTheorem46BinaryInput_proved
  have hderived := publishedDerivedNormalQuarterBinary_proved
  have hONanScott := PrimitiveSocleRawStructure.publishedONanScottStructure
  have h55 := publishedTheorem55Binary_of_proposition53 h53
  have publishedSix :=
    DegreeSixThreeByTwoClassificationProof.publishedDegreeSixThreeByTwoAffineClassification
  have publishedThree := DegreeSixThreePairClassificationProof.representativeClassification
  let publishedSmall := BinaryAffineSmallCatalogueData.ofPrimitiveSixteen published16
  let publishedFinite := publishedPrimitiveAffineFiniteInput_of_binary_and_genericTwentySeven
    publishedSmall
    (DegreeTwentyFiveActualProjectiveData.publishedDegreeTwentyFiveLinearData
      burnsideTwoPrimeSolvability PGLTwoFiveIsomorphism.publishedProjectiveIsomorphism)
    (primitiveAffineEightyOne_complement_le_cube hcomp)
    (degreeFiveSource_of_publishedClassification DegreeFiveAffineClassification.classification)
  have h8 := RDTDegreeEightExceptionalProof.publishedDegreeEightExceptional
  have h62 := CFSGSolubleOrbitConsequences.publishedProposition62_proved
  have hM4 := CFSGConstructedContainersGlobal.marked_bound
    fullLit.kovacsPraeger fullLit.kovacsPraegerBinary h55 h53 h57 h8 hderived
    rdt46 hodd h62 hAG
  exact T1_of_globalMarkedMoment_actualPrimitiveAndTwelveConsumers fullLit hM4 hZmud hcomp hodd
    hExceptionalOrbits hPrimitiveGen hSimpleIndex hLMM
    hTraceyRefined hTraceyPerm hSimpleGen
    publishedSmall publishedFinite
    (hONanScott.toSocleDichotomy hSimpleIndex) hMN
    publishedSix published8 published16 publishedThree

/-- The same published inputs imply all three approved asymptotic targets. -/
theorem allTargets_of_published_inputs_actualConsumers
    (lit : PreE7CharacterPublishedInputs)
    (hcomp : PrimitiveCompositionLengthInput)
    (h53 : ActualCaseIITargetStructure.PublishedProposition53Binary)
    (h57 : RDTExcessStructure.PublishedTheorem57Binary)
    (hodd : OrdinarySubgroupUpper.PublishedTheoremOneUpper)
    (hAG : PublishedAschbacherGuralnickSolubleGeneration)
    (hExceptionalOrbits : TraceyCorollaryThreeTwelveRawInput)
    (hPrimitiveGen : PrimitiveNormalGeneratorInput)
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput)
    (hSimpleGen : FiniteSimpleTwoGeneratorBound)
    (hSimpleIndex : PrimitiveSocleRawStructure.PublishedSimpleIndexBounds)
    (hMN : McIverNeumannPermutationGeneratorBound)
    (published16 : PrimitiveSixteenCanonicalCatalogue.PublishedClassification)
    : AllTargets := by
  exact allTargets_iff_T1.mpr (T1_of_published_inputs_actualConsumers
    lit hcomp h53 h57
    hodd hAG hExceptionalOrbits
    hPrimitiveGen hLMM
    hTraceyPerm
    hSimpleGen
    hSimpleIndex hMN
    published16)


end SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu
