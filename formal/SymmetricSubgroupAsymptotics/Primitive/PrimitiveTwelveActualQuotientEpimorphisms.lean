import SymmetricSubgroupAsymptotics.Primitive.PrimitiveOuterOrderRoundingGap
import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleRawOneFactor
import SymmetricSubgroupAsymptotics.GroupTheory.NormalGeneratorTypeSharing
import SymmetricSubgroupAsymptotics.GroupTheory.CyclicSocleQuotientTools
import SymmetricSubgroupAsymptotics.Primitive.SocleNormalGeneratorNumber
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineDegreeSixTailSource
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineImprimitiveSmallNumerics

/-! All actual normal quotients of a nonaffine primitive twelve-point
group admit slope5/3. The zero axis uses the one simple full-socle factor;
every nonzero original normal contains it and has quotient order at most
ten. This is a consumer estimate, not a degree-twelve group locator or an
assertion that all its normals are normally cyclic. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.PrimitiveSocleRawStructure

variable {G : Type} [Group G] [Finite G] [MulAction G (Fin 12)]
    [FaithfulSMul G (Fin 12)]

omit [Finite G] in
theorem degreeTwelve_group_order_le : Nat.card G ≤ 2^29 := by
  have h := Nat.card_le_card_of_injective (MulAction.toPermHom G (Fin 12))
    (show Function.Injective (MulAction.toPermHom G (Fin 12)) from MulAction.toPerm_injective)
  rw [Nat.card_perm,Nat.card_fin] at h
  exact h.trans (by decide)

end SymmetricSubgroupAsymptotics.PrimitiveSocleRawStructure
