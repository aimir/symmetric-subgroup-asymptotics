import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFFourFieldTwoOrdinaryCoarse

/-! Native small-action exclusion from the actual order's q^6 divisor.
Only thirteen small integers are checked, not an action or model census. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeGTwoFFourLeastIndexThirteen
open CFSG.Timmesfeld.ExceptionalOrders
open PrimitiveSocleRawStructure CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

private theorem from_divisor (τ : Tag) (K : Type) [Field K] [Finite K]
    [IsSimpleGroup (adjointGroup τ K)] (hq : 3 ≤ Nat.card K)
    (hdiv : (Nat.card K)^6 ∣ Nat.card (adjointGroup τ K))
    (ell : ℕ) (hell : LeastProperIndex (adjointGroup τ K) ell) : 13 ≤ ell := by
  letI := finite_modGL (τ := τ) (K := K)
  have hi : Nat.card K ≤ ell := by
    obtain ⟨H,hH,he⟩ := hell.1
    simpa only [he] using! NativeChevalleyFieldIndexLowerBound.field_card_le_proper_index τ K H hH
  have hd := hdiv.trans
    (SimpleLeastIndexStrictOrdinaryGenerators.card_dvd_factorial (adjointGroup τ K) ell hell)
  have hm : ∀ q : Fin 13, 3 ≤ q.val → ¬ (q.val^6 ∣ (12 : ℕ).factorial) := by decide +kernel
  by_contra hh
  exact hm ⟨Nat.card K,by omega⟩ hq (hd.trans (Nat.factorial_dvd_factorial (by omega)))

theorem g2_least_index (K : Type) [Field K] [Finite K]
    [IsSimpleGroup (adjointGroup .G2 K)] (hq : 3 ≤ Nat.card K)
    (ell : ℕ) (hell : LeastProperIndex (adjointGroup .G2 K) ell) : 13 ≤ ell := by
  apply from_divisor .G2 K hq _ ell hell
  rw [card_adjointGroup_G2]
  exact ⟨((Nat.card K)^6-1)*((Nat.card K)^2-1),by unfold CFSG.Open.ordG2; ring⟩

theorem f4_least_index (K : Type) [Field K] [Finite K]
    [IsSimpleGroup (adjointGroup .F4 K)] (hq : 3 ≤ Nat.card K)
    (ell : ℕ) (hell : LeastProperIndex (adjointGroup .F4 K) ell) : 13 ≤ ell := by
  apply from_divisor .F4 K hq _ ell hell
  rw [card_adjointGroup_F4]
  refine ⟨(Nat.card K)^18*((Nat.card K)^12-1)*((Nat.card K)^8-1)*
    ((Nat.card K)^6-1)*((Nat.card K)^2-1),?_⟩
  unfold CFSG.Open.ordF4
  ring

theorem actual_g2_least_index (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩)]
    (ell : ℕ) (hell : LeastProperIndex (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) ell) :
    13 ≤ ell := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.G2 q,hv⟩
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_G2 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  let e := TauCetiNativeGTwoFFourOuterBudget.g2EquivAdjoint q hv d.fixedField hK
  letI : IsSimpleGroup (adjointGroup .G2 d.fixedField) := e.symm.isSimpleGroup
  exact g2_least_index d.fixedField (by rw [hK]; exact hv.1) ell
    (TauCetiNativeGTwoFFourLeastIndexSquare.transport_least e ell hell)

theorem actual_f4_least_index (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩)]
    (hq : 3 ≤ q.card) (ell : ℕ)
    (hell : LeastProperIndex (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) ell) : 13 ≤ ell := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q,hv⟩
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  let e := TauCetiNativeGTwoFFourOuterBudget.f4EquivAdjoint q hv d.fixedField hK
  letI : IsSimpleGroup (adjointGroup .F4 d.fixedField) := e.symm.isSimpleGroup
  exact f4_least_index d.fixedField (by rw [hK]; exact hq) ell
    (TauCetiNativeGTwoFFourLeastIndexSquare.transport_least e ell hell)

end SymmetricSubgroupAsymptotics.NativeGTwoFFourLeastIndexThirteen
