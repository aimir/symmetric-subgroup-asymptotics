import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C1ImprimitiveNumerics
import SymmetricSubgroupAsymptotics.GroupTheory.OriginalMinimalBlock
import SymmetricSubgroupAsymptotics.GroupTheory.PermutationChiefWeight
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveTernaryThreeTenthsWeight
import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryRelaxedStabilityArithmetic
import SymmetricSubgroupAsymptotics.GroupTheory.SemisimpleChiefWeightQuotientBound
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveOuterOrderRoundingGap
import SymmetricSubgroupAsymptotics.Primitive.SmallAbelianQuotientPermutationSix
import SymmetricSubgroupAsymptotics.Primitive.SmallPrimeTransitiveNormalQuotientDivisor
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveSimpleSocleExcludesSolubleNormal
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveNaturalSocleQuotient
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteGeneratorEquivWordCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenInterfaces
import SymmetricSubgroupAsymptotics.GroupTheory.CoinducedOrbitFixedHead
import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairTernaryOrbitHead
import SymmetricSubgroupAsymptotics.GroupTheory.PrimeRelativeHeadNormalGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRowsAndLinearRelations
import SymmetricSubgroupAsymptotics.Primitive.Affine.MetacyclicGeneratorPair
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRows12And14Complements
import SymmetricSubgroupAsymptotics.GroupTheory.PermutationPolynomialOrbitGenerators
import Mathlib.Data.Fin.Embedding
import SymmetricSubgroupAsymptotics.GroupTheory.OddPrimeDihedralNormalChain
import Mathlib.GroupTheory.NoncommCoprod
import SymmetricSubgroupAsymptotics.Primitive.Affine.QuotientSocleRelativeHead
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRows11And20Complements
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPrimitiveSixteenRows13And15Complements
import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryPlaneDihedralAffineNormalGenerators
import SymmetricSubgroupAsymptotics.GroupTheory.PermutationFunctionSelfDual
import SymmetricSubgroupAsymptotics.Primitive.Affine.PermutationStabilizerTransport
import SymmetricSubgroupAsymptotics.GroupTheory.CoinducedGroupLocalTransport
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineZeroCoreCoinducedConsumer
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveEightCanonicalMatch
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightRow19AffineTop
import SymmetricSubgroupAsymptotics.GroupTheory.PerfectSmallPermutationEmbedding
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveSemisimpleRoundingCompression
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveDegreeSixFiveDivisibility
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveDegreeSixRecognition
import SymmetricSubgroupAsymptotics.Primitive.SixPointGroupOrderConstraints
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSoclePointTransport
import SymmetricSubgroupAsymptotics.Primitive.DegreeNineTransitiveNormalQuotient
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineSmallTernaryConsumers
import SymmetricSubgroupAsymptotics.GroupTheory.LocalSemisimpleMarginCompression
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveDegreeSevenElevenRoundingCompression

/-! The high frontier without the composition catalogue retains the original
six structural owners and adds only actual nonaffine primitive degree10/12.
The new cases carry actual-kernel semisimple compression; the original
normal pair and the untouched complement can therefore be retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics
open PrimitiveSocleRawStructure
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

/-- Actual primitive semisimple owner on the original point set and group. -/
def TernaryHighPrimitiveSemisimpleOwner (A X : Type) [Group A] [Finite A]
    [Finite X] [MulAction A X] : Prop :=
  MulAction.IsPreprimitive A X ∧ (Nat.card X=10 ∨ Nat.card X=12) ∧
    Nonempty (NonaffineData A X)

private theorem high_primitive_ten_twelve_nonaffine
    {A X : Type} [Group A] [Finite A] [Finite X] [MulAction A X]
    [FaithfulSMul A X] [MulAction.IsPreprimitive A X] [Nontrivial X]
    (hdegree : Nat.card X=10 ∨ Nat.card X=12)
    (N : Subgroup A) [N.Normal]
    (hhigh : 3*Nat.card X<20*Module.finrank (ZMod 3) (primeRelativeCharacters 3 N)) :
    Nonempty (NonaffineData A X) := by
  cases Classical.choice (publishedONanScottStructure A X) with
  | inl D => exact ⟨D⟩
  | inr P =>
      have hh := P.small_ternaryRelativeHead_strict inferInstance (by omega)
        (by omega) (by omega) N
      omega

end SymmetricSubgroupAsymptotics
