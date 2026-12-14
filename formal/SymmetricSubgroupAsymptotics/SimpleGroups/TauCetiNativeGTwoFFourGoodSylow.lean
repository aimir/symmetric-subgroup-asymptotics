module

public import SymmetricSubgroupAsymptotics.SimpleGroups.NativeChevalleyDefiningGoodSylow
public import CFSG.Adapters.TauCetiExceptional.BridgeG2
public import CFSG.Adapters.TauCetiExceptional.EvenBridgeG2
public import CFSG.Adapters.TauCetiExceptional.BridgeF4
public import CFSG.Adapters.TauCetiExceptional.EvenBridgeF4

@[expose] public section

/-! Genuine native G2/F4 defining-prime witnesses in EVERY characteristic.
The only field parameter identity is cardinality, as in the actual proved
upstream carrier bridge. No OLD-model simplicity or desired numerical input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourGoodSylow
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSGReduction

 theorem actualGTwo_goodSylowPrime (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = q.card) (p : ℕ) [Fact p.Prime] [CharP K p] :
    GoodSylowPrime (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) p := by
  letI : Finite (ModGL Tag.G2 K) := finite_modGL
  have he : Nonempty (AdjointQuotient Tag.G2 K ≃*
      TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) := by
    by_cases hp : q.p = 2
    · exact CFSG.TauCetiBridge.Even.untwistedBridgeEven_G2 q hv hp K hK
    · exact CFSG.TauCetiBridge.untwistedBridge_G2 q hv hp K hK
  obtain ⟨e⟩ := he
  exact goodSylowPrime_map e
    (NativeChevalleyDefiningGoodSylow.adjointQuotient_goodSylowPrime Tag.G2 K p)

 theorem actualFFour_goodSylowPrime (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = q.card) (p : ℕ) [Fact p.Prime] [CharP K p] :
    GoodSylowPrime (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) p := by
  letI : Finite (ModGL Tag.F4 K) := finite_modGL
  have he : Nonempty (AdjointQuotient Tag.F4 K ≃*
      TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) := by
    by_cases hp : q.p = 2
    · exact CFSG.TauCetiBridge.Even.untwistedBridgeEven_F4 q hv hp K hK
    · exact CFSG.TauCetiBridge.untwistedBridge_F4 q hv hp K hK
  obtain ⟨e⟩ := he
  exact goodSylowPrime_map e
    (NativeChevalleyDefiningGoodSylow.adjointQuotient_goodSylowPrime Tag.F4 K p)

 theorem nativeGTwo_goodSylowPrime (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid) :
    GoodSylowPrime (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) q.p := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.G2 q, hv⟩
  letI : Fact q.p.Prime := ⟨q.prime_p⟩
  letI : CharP d.fixedField q.p := by
    have hc : d.characteristic = q.p := TauCeti.LieTypeIndex.characteristic_G2 q
    exact hc ▸ (inferInstance : CharP d.fixedField d.characteristic)
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_G2 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  exact actualGTwo_goodSylowPrime q hv d.fixedField hK q.p

 theorem nativeFFour_goodSylowPrime (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid) :
    GoodSylowPrime (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) q.p := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q, hv⟩
  letI : Fact q.p.Prime := ⟨q.prime_p⟩
  letI : CharP d.fixedField q.p := by
    have hc : d.characteristic = q.p := TauCeti.LieTypeIndex.characteristic_F4 q
    exact hc ▸ (inferInstance : CharP d.fixedField d.characteristic)
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  exact actualFFour_goodSylowPrime q hv d.fixedField hK q.p

end SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourGoodSylow
