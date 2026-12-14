module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFFourFieldTwoAllFactorCoarse

@[expose] public section

/-! Actual classified native F4(2), retaining the SAME D and isomorphism. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeFFourFieldTwoAllFactorCoarse
open PrimitiveSocleRawStructure
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]
    (D : NonaffineData G X)

theorem genRank_le_ceiling (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid) (hq : q.card = 2)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q, hv⟩
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, hq]
    decide)
  let ea := TauCetiNativeGTwoFFourOuterBudget.f4EquivAdjoint q hv d.fixedField hK
  exact NativeFFourFieldTwoAllFactorCoarse.genRank_le_ceiling D d.fixedField
    (hK.trans hq) (e.trans ea)

end SymmetricSubgroupAsymptotics.TauCetiNativeFFourFieldTwoAllFactorCoarse
