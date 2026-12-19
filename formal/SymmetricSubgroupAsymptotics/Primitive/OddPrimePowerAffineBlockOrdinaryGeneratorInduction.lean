import SymmetricSubgroupAsymptotics.Primitive.OddPrimePowerAffineBlockPairCompression
import Mathlib.Data.Nat.Prime.Basic
import SymmetricSubgroupAsymptotics.GroupTheory.BlockMonomialPolynomialOrbitGenerators
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineOddOrdinaryInduction
import SymmetricSubgroupAsymptotics.GroupTheory.AbelianKernelOrdinaryGeneration
import SymmetricSubgroupAsymptotics.GroupTheory.RepresentationDualSubquotientGenerators
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.LinearSemidirectUniformNormalGenerators
import SymmetricSubgroupAsymptotics.GroupTheory.OriginalMinimalBlock

/-! All odd-prime-power affine block components of degree at least five
satisfy sharp ordinary-generator induction. Both kernels are the actual
correlated normal subgroups; only their proved abelianity permits use of
ambient normal generators. The smaller quotient uses inverse pairs and
retains its rounded S3 exception. No same-degree callback occurs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OddPrimePowerAffineBlockOrdinaryGeneratorInduction
open OddPrimePowerAffineBlockCoordinates OddPrimePowerAffineBlockPairCompression
open PermutationOrdinarySmallerActions

variable {G Ω X : Type} [Group G] [Finite G] [Finite Ω] [Finite X]
    [MulAction G Ω] [MulAction G X] [MulAction.IsPretransitive G X]
    [FaithfulSMul G Ω]
    (b : Ω → X) (hb : ∀ (g : G) (ω : Ω), b (g • ω) = g • b ω)
    (x₀ : X) [Nontrivial (originalBlockFibre b x₀)]
    (P : PrimitiveAffineProfile (Component b hb x₀) (originalBlockFibre b x₀))
    (hprimitive : MulAction.IsPreprimitive (Component b hb x₀) (originalBlockFibre b x₀))
    (C : P.ElementaryChart hprimitive) (origin : originalBlockFibre b x₀)

include hprimitive C origin in
theorem normalGen_translationKernel_le_half [Nontrivial X] :
    MarkedC4.normalGen (translationKernel b hb x₀ P origin) ≤ C.d*(Nat.card X/2) := by
  letI : Fact P.p.Prime := C.primeFact
  letI : Fintype X := Fintype.ofFinite X
  have huniform : UniformSubrepresentationGeneratorBound
      (blockRepresentation b hb x₀ P hprimitive C) (C.d*(Nat.card X/2)) := by
    simpa only [PrimitiveAffineProfile.ElementaryChart.d] using!
      BlockMonomialPolynomialOrbitGenerators.uniform_of_transitive
        (blockRepresentation b hb x₀ P hprimitive C)
        (blockRepresentation_single b hb x₀ P hprimitive C)
  have hquot : UniformSubrepresentationGeneratorBound
      (elementaryChart b hb x₀ P hprimitive C origin).quotientRepresentation.ρ
      (C.d*(Nat.card X/2)) := by
    apply UniformSubrepresentationGeneratorBound.of_comp
      (elementaryChart b hb x₀ P hprimitive C origin).quotientRepresentation.ρ
      (QuotientGroup.mk' (translationKernel b hb x₀ P origin))
    change UniformSubrepresentationGeneratorBound
      (show Representation (ZMod P.p) G (kernelSpace b hb x₀ P hprimitive C origin) from
        (elementaryChart b hb x₀ P hprimitive C origin).quotientRepresentation.ρ.comp
          (QuotientGroup.mk' (translationKernel b hb x₀ P origin))) (C.d*(Nat.card X/2))
    exact huniform.of_injective (kernelInclusion b hb x₀ P hprimitive C origin)
      (kernelSpace b hb x₀ P hprimitive C origin).subtype_injective
  exact ElementaryUniformNormalGenerators.kernel_normalGen_le
    (translationKernel b hb x₀ P origin) (elementaryChart b hb x₀ P hprimitive C origin)
    (C.d*(Nat.card X/2)) hquot (translationKernel b hb x₀ P origin) le_rfl


end SymmetricSubgroupAsymptotics.OddPrimePowerAffineBlockOrdinaryGeneratorInduction
