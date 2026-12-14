module

public import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiNativeGTwoAdjointCarrierData
public import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiNativeFFourAdjointCarrierData
public import SymmetricSubgroupAsymptotics.SimpleGroups.NativeGTwoFFourOuterOrder
public import SymmetricSubgroupAsymptotics.SimpleGroups.NativeChevalleyFieldIndexLowerBound
public import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiNativeGTwoFFourGoodSylow
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.F4.CFSGFFourOuterBudgetNumerics

@[expose] public section

/-! All-characteristic sufficient outer budgets on the SAME actual native
G2/F4 classification carriers. No historical-source simplicity is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourOuterBudget
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open PrimitiveSocleRawStructure

private theorem budget_of_native_equiv {G : Type} [Group G] [IsSimpleGroup G]
    (τ : Tag) (K : Type) [Field K] [Finite K] (e : G ≃* adjointGroup τ K)
    (q : CFSG.PrimePower) (hK : Nat.card K = q.order)
    (hout : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer
      (adjointGroup τ K)) ≤ 2 * q.exponent)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    SufficientOuterOrderBudget ell (Nat.card (Outer G)) := by
  letI : IsSimpleGroup (adjointGroup τ K) := e.symm.isSimpleGroup
  obtain ⟨H, hH, hindex⟩ := hell.1
  have hproper : H.map e.toMonoidHom ≠ ⊤ := by
    intro he
    apply hH
    apply top_unique
    intro x _
    have hx : e x ∈ H.map e.toMonoidHom := he ▸ Subgroup.mem_top _
    obtain ⟨y, hy, hyx⟩ := hx
    exact (e.injective hyx) ▸ hy
  have hd := NativeChevalleyFieldIndexLowerBound.field_card_le_proper_index
    τ K (H.map e.toMonoidHom) hproper
  rw [show (H.map e.toMonoidHom).index = H.index from H.index_map_equiv e, hK, hindex] at hd
  have ho : Nat.card (Outer G) ≤ 2 * q.exponent := by
    change Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer G) ≤ _
    rw [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv]
    exact hout
  exact CFSGFFourOuterBudgetNumerics.budget_of_base_lower q ell _ hd ho

 theorem g2_sufficient_outer_budget (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    (ell : ℕ) (hell : LeastProperIndex (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) ell) :
    SufficientOuterOrderBudget ell
      (Nat.card (Outer (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩))) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.G2 q, hv⟩
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_G2 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  have hKpow : Nat.card d.fixedField = q.p ^ q.exponent :=
    hK.trans (TauCeti.PrimePower.card_def q)
  let pp : CFSG.PrimePower := ⟨q.p, q.exponent, q.prime_p, q.exponent_pos⟩
  have hthree : 3 ≤ q.p ^ q.exponent := by
    simpa only [TauCeti.PrimePower.card_def] using
      (TauCeti.LieTypeIndex.inStandardRange_iff (.G2 q)).mp
        ((TauCeti.LieTypeIndex.valid_iff (.G2 q)).mp hv).1
  refine budget_of_native_equiv .G2 d.fixedField (g2EquivAdjoint q hv d.fixedField hK)
    pp hKpow ?_ ell hell
  exact NativeGTwoFFourOuterOrder.g2_card_le q.p q.exponent q.prime_p q.exponent_pos
    d.fixedField hKpow hthree

 theorem f4_sufficient_outer_budget (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    (ell : ℕ) (hell : LeastProperIndex (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) ell) :
    SufficientOuterOrderBudget ell
      (Nat.card (Outer (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩))) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q, hv⟩
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  have hKpow : Nat.card d.fixedField = q.p ^ q.exponent :=
    hK.trans (TauCeti.PrimePower.card_def q)
  let pp : CFSG.PrimePower := ⟨q.p, q.exponent, q.prime_p, q.exponent_pos⟩
  refine budget_of_native_equiv .F4 d.fixedField (f4EquivAdjoint q hv d.fixedField hK)
    pp hKpow ?_ ell hell
  exact NativeGTwoFFourOuterOrder.f4_card_le q.p q.exponent q.prime_p q.exponent_pos
    d.fixedField hKpow

end SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourOuterBudget
