import SymmetricSubgroupAsymptotics.Binary.BinaryConjugateTripleRelativeHead
import SymmetricSubgroupAsymptotics.GroupTheory.SylowActualNormalizerLift
import SymmetricSubgroupAsymptotics.GroupTheory.TwoBlockWreathNormalGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeFour.PrimitiveAffineDegreeFourEightClosedSource
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeFour.PrimitiveAffineDegreeFourFourBlockOriginalSource
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeFour.PrimitiveAffineDegreeFourZeroCoreBinaryBridge
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeFour.PrimitiveAffineDegreeFourZeroCoreFourPointSocleSource
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRowsAndLinearRelations
import SymmetricSubgroupAsymptotics.Primitive.Affine.MetacyclicGeneratorPair
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRows12And14Complements
import SymmetricSubgroupAsymptotics.GroupTheory.PermutationPolynomialOrbitGenerators
import Mathlib.Data.Fin.Embedding
import SymmetricSubgroupAsymptotics.GroupTheory.OddPrimeDihedralNormalChain
import Mathlib.GroupTheory.NoncommCoprod
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRows11And20Complements
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRows13And15Complements
import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryPlaneDihedralAffineNormalGenerators
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveEightCanonicalMatch
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeFourSixteenZeroCoreColdSource

/-! Actual degree4 residue assembly. The degree16 top is retained as a
faithful comparator of the original zero-core action, so no primitive16
classification or stronger finite-frame rank statement is needed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

def degreeFourZeroCoreActualResidualSource
    (hZmud : ZmudFaithfulCharacterTupleInput) (lit : PreE7CharacterLiterature)
    (published8 : DegreeEightCanonicalCatalogue.PublishedClassification)
    (hMN : McIverNeumannPermutationGeneratorBound)
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyLog : TraceyAffineInducedModuleInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput) : DegreeFourZeroCoreResidualSource := by
  intro w U hw basePoint block P inst hres hr hs hD
  exact match degreeFourZeroCoreExceptionalExhaustion block P
      hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm hr hD hs with
    | .inl source => source
    | .inr residue => Classical.choice (by
        rcases residue.down with hs2 | hs4 | hs8 | hs16
        · exact ⟨degreeFourZeroCoreTwoBlockSource block P hr hD hs2⟩
        · exact ⟨degreeFourFourBlockSource_of_retainedSocles block P hZmud lit hr hs4
            (fun N _ => degreeFourZeroCore_fourPoint_quotientSocle_le_two block P hMN hr hs4 hD N)⟩
        · exact ⟨degreeFourZeroCoreEightBlockSource_of_verifiedFrames block P
            hZmud lit (degreeFourZeroCoreEightBridgeInput_of_binarySchur
              hMN hTraceyPerm block P) hr hD hs8
                (degreeFourZeroCoreEightFrameBounds_of_published published8 block P hr hD hs8)⟩
        · exact ⟨degreeFourSixteenZeroCoreColdSource block P hTraceyPerm hr hs16 hD⟩)

def degreeFourActualResidualSource
    (hZmud : ZmudFaithfulCharacterTupleInput) (lit : PreE7CharacterLiterature)
    (published8 : DegreeEightCanonicalCatalogue.PublishedClassification)
    (hMN : McIverNeumannPermutationGeneratorBound)
    (hClifford : CliffordHomogeneousRestriction.Input)
    (hTraceyHalf : TraceyAffineHalfInducedModuleInput)
    (hTraceyLog : TraceyAffineInducedModuleInput)
    (hTraceyRefined : TraceyRefinedInducedModuleInput)
    (hTraceyPerm : TraceyPermutationGeneratorInput) : PrimitiveAffineResidualDegreeSource 4 :=
  degreeFourResidualSource_of_zeroCore hZmud lit hMN hClifford hTraceyPerm
    (degreeFourZeroCoreActualResidualSource hZmud lit published8 hMN
      hTraceyHalf hTraceyLog hTraceyRefined hTraceyPerm)

end SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
