module

public import SymmetricSubgroupAsymptotics.Markers.MarkedC4GeneratorNumbers
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeGTwoCoxeterGeneration
public import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiNativeGTwoAdjointCarrierData

@[expose] public section

/-! Every valid actual native G2 carrier is two-generated, all characteristics. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeGTwoTwoGeneration

 theorem twoGenerated (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.G2 q).Valid) :
    CFSGGeneration.TwoGenerated (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.G2 q,hv⟩
  have hK : Nat.card d.fixedField=q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_G2 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  let e := TauCetiNativeGTwoFFourOuterBudget.g2EquivAdjoint q hv d.fixedField hK
  exact CFSGGeneration.of_mulEquiv e.symm
    (NativeGTwoCoxeterGeneration.twoGenerated d.fixedField (by
      rw [hK]
      exact (TauCeti.LieTypeIndex.inStandardRange_iff (.G2 q)).mp
        ((TauCeti.LieTypeIndex.valid_iff (.G2 q)).mp hv).1))

 theorem genRank_le_two (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.G2 q).Valid) :
    MarkedC4.genRank (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) ≤ 2 := by
  obtain ⟨S,hS,hcard⟩ := twoGenerated q hv
  exact (MarkedC4.genRank_le hS).trans hcard

end SymmetricSubgroupAsymptotics.TauCetiNativeGTwoTwoGeneration
