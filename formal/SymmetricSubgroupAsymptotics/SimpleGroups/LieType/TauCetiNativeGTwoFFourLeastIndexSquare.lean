module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
public import SymmetricSubgroupAsymptotics.SimpleGroups.NativeGTwoFFourLeastIndexSquare

@[expose] public section

/-! Least-index square bounds on the actual validated native constructors.
No old projective-model simplicity, comparison, or order hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourLeastIndexSquare
open PrimitiveSocleRawStructure
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open TauCetiNativeGTwoFFourOuterBudget

 theorem transport_least {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (ell : ℕ) (h : LeastProperIndex G ell) : LeastProperIndex H ell :=
  CFSGReduction.leastProperIndex_of_mulEquiv e ell h

 theorem g2_least_index_square (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    (ell : ℕ) (hell : LeastProperIndex (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) ell) :
    ell^2 < Nat.card (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.G2 q,hv⟩
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_G2 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  let e := g2EquivAdjoint q hv d.fixedField hK
  have hh := NativeGTwoFFourLeastIndexSquare.g2_square d.fixedField
    (by
      rw [hK]
      exact (TauCeti.LieTypeIndex.inStandardRange_iff (.G2 q)).mp
        ((TauCeti.LieTypeIndex.valid_iff (.G2 q)).mp hv).1) ell (transport_least e ell hell)
  rw [← Nat.card_congr e.toEquiv] at hh
  exact hh

 theorem f4_least_index_square (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    (ell : ℕ) (hell : LeastProperIndex (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) ell) :
    ell^2 < Nat.card (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q,hv⟩
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  let e := f4EquivAdjoint q hv d.fixedField hK
  have hh := NativeGTwoFFourLeastIndexSquare.f4_square d.fixedField ell
    (transport_least e ell hell)
  rw [← Nat.card_congr e.toEquiv] at hh
  exact hh

 theorem g2_sufficient_index (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩)]
    (ell : ℕ) (hell : LeastProperIndex (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) ell) :
    ell^2 < Nat.card (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) ∧
      SufficientOuterOrderBudget ell
        (Nat.card (Outer (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩))) :=
  ⟨g2_least_index_square q hv ell hell, g2_sufficient_outer_budget q hv ell hell⟩

 theorem f4_sufficient_index (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    [IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩)]
    (ell : ℕ) (hell : LeastProperIndex (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) ell) :
    ell^2 < Nat.card (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) ∧
      SufficientOuterOrderBudget ell
        (Nat.card (Outer (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩))) :=
  ⟨f4_least_index_square q hv ell hell, f4_sufficient_outer_budget q hv ell hell⟩

end SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourLeastIndexSquare
