module

public import SymmetricSubgroupAsymptotics.Markers.MarkedC4GeneratorNumbers
public import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiNativeFFourAdjointCarrierData
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFFourAtLeastThreeGeneration

@[expose] public section

/-! Actual native F4 two-generation for every field of cardinality at least three.
The field-two case is deliberately separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeFFourTwoGenerationExceptTwo

theorem twoGenerated (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    (hq : 3 ≤ q.card) :
    CFSGGeneration.TwoGenerated (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q, hv⟩
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  let e := TauCetiNativeGTwoFFourOuterBudget.f4EquivAdjoint q hv d.fixedField hK
  exact CFSGGeneration.of_mulEquiv e.symm
    (NativeFFourAtLeastThreeGeneration.twoGenerated d.fixedField (by rw [hK]; exact hq))

theorem genRank_le_two (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    (hq : 3 ≤ q.card) :
    MarkedC4.genRank (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) ≤ 2 := by
  obtain ⟨S, hS, hcard⟩ := twoGenerated q hv hq
  exact (MarkedC4.genRank_le hS).trans hcard

end SymmetricSubgroupAsymptotics.TauCetiNativeFFourTwoGenerationExceptTwo
