import SymmetricSubgroupAsymptotics.Primitive.TwelvePairActualKernelQuotientSum
import SymmetricSubgroupAsymptotics.Primitive.WidthTwentyFourBinaryRankTailResidual
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoSixPairGeneralSourceAssembly
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyRefinedInducedModuleProof
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyPermutationFormulaConsequences
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawONanScottProof
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineProfileParity
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveSixExactProfileNormalGenerators

/-! A primitive actual twelve-point top supplies the width24 complete
binary-pair source directly. Only the retained ordinary simple-index
estimate and generator theorem are used; neither catalogue correspondence
nor a small quotient/socle assertion is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveTwelvePairActualSource
open Non2UnipotentPrefixFiniteMenu PrimitiveSocleRawStructure
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer

/-- The actual twelve-point permutation module costs at most four
vectors because the prime-to-three factor is three. -/
theorem natural_uniform {G : Type} [Group G] [Finite G]
    [MulAction G (Fin 12)] [MulAction.IsPretransitive G (Fin 12)] :
    UniformSubrepresentationGeneratorBound
      (permutationFunctionRepresentation (ZMod 2) G (Fin 12)) 4 := by
  obtain ⟨H,hb,hu⟩ := traceyRefinedInducedModuleInput_proved.permutation
    G (Fin 12) 0 (by simp)
  have hp := hb.primeTo 3 1 Nat.prime_three (by decide) (by decide)
    (by norm_num : 3^1 ∣ Nat.card (Fin 12))
  have hH : H ≤ 4 := by
    norm_num at hp
    exact_mod_cast hp
  exact uniformSubrepresentationGeneratorBound_mono _ hu hH

variable (p : PreE7PairActionClass 12)
    (F : BinaryPairFrame (preE7PairAction 12 p) (Fin 12))
    [MulAction.IsPreprimitive F.top.range (Fin 12)]

end SymmetricSubgroupAsymptotics.PrimitiveTwelvePairActualSource
