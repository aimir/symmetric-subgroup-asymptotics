module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeChevalleyRootOrdinaryGenerators
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeGTwoFFourLeastIndexSquare
public import SymmetricSubgroupAsymptotics.Primitive.Socle.PrimitiveSocleOneFactorRootStarOrdinaryTail
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.NineLinearLogOrdinaryGeneratorTail

@[expose] public section

/-! Actual native G2/F4 one-factor coarse tail, retaining the same D and e.
No two-generation assumption is used. The finite range n<256 remains separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeGTwoFFourOneFactorOrdinaryTail
open PrimitiveSocleRawStructure CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (D : NonaffineData G X)

private theorem from_native (hk : D.factorCount=1)
    (τ : Tag) (hr : τ.rank ≤ 4) (K : Type) [Field K] [Finite K]
    (e : D.Simple ≃* adjointGroup τ K)
    (ell : ℕ) (hell : LeastProperIndex D.Simple ell)
    (houter : SufficientOuterOrderBudget ell (Nat.card (Outer D.Simple))) :
    (MarkedC4.genRank G : ℝ) ≤ 9*Real.logb 2 (Nat.card X : ℝ)+3 := by
  letI := finite_modGL (τ := τ) (K := K)
  letI : IsSimpleGroup (adjointGroup τ K) := e.symm.isSimpleGroup
  obtain ⟨H,hH,hindex⟩ := hell.1
  have hell0 : 0 < ell := by
    have hh := H.one_lt_index_of_ne_top hH
    omega
  have hellDegree := PrimitiveSocleLeastIndexDegreeComparison.least_index_le_degree D ell hell
  have hm := TauCetiNativeGTwoFFourLeastIndexSquare.transport_least e ell hell
  obtain ⟨U,hU,hUi⟩ := hm.1
  have hfield := NativeChevalleyFieldIndexLowerBound.field_card_le_proper_index τ K U hU
  rw [hUi] at hfield
  have hKn : Nat.card K ≤ Nat.card X := hfield.trans hellDegree
  have hlog : Nat.log 2 (Nat.card K) ≤ Nat.log 2 (Nat.card X) := Nat.log_mono_right hKn
  have hraw := NativeChevalleyRootOrdinaryGenerators.genRank_le_twice_rank_log τ K
  rw [← CoprimeNilpotentProductGenerators.genRank_mulEquiv e] at hraw
  have hsimple : MarkedC4.genRank D.Simple ≤ 8*Nat.log 2 (Nat.card X) := by
    calc
      _ ≤ (2*τ.rank)*Nat.log 2 (Nat.card K) := hraw
      _ ≤ 8*Nat.log 2 (Nat.card X) := Nat.mul_le_mul (by omega) hlog
  let L := Real.logb 2 (Nat.card X : ℝ)
  have hlogR : (Nat.log 2 (Nat.card X) : ℝ) ≤ L := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by positivity : (0:ℝ)<(2:ℝ)^(Nat.log 2 (Nat.card X)))
      (show (2:ℝ)^(Nat.log 2 (Nat.card X)) ≤ (Nat.card X:ℝ) by
        exact_mod_cast Nat.pow_log_le_self 2 (hell0.trans_le hellDegree).ne')
    simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] using! hh
  have hsRank : (MarkedC4.genRank D.Simple : ℝ) ≤ 8*L := by
    have hh : (MarkedC4.genRank D.Simple : ℝ) ≤ 8*(Nat.log 2 (Nat.card X):ℝ) := by
      exact_mod_cast hsimple
    linarith only [hh,hlogR]
  have hout := houter.log_six_of_le hell0 hellDegree
  have hLcard : L ≤ (Nat.card X : ℝ) := CFSGCoarsePrimitiveNumerics.logb_nat_le_nat _
  have hout8 : (Nat.card (Outer D.Simple) : ℝ) ≤ 8*(Nat.card X : ℝ) := by
    nlinarith only [hout,hLcard,(Nat.cast_nonneg (Nat.card X) : (0 : ℝ) ≤ Nat.card X)]
  have hdegree0 : (0 : ℝ) < Nat.card X := by
    exact_mod_cast (hell0.trans_le hellDegree)
  have houtLog : Real.logb 2 (Nat.card (Outer D.Simple) : ℝ) ≤ 3+L := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast (Nat.card_pos (α := Outer D.Simple))) hout8
    rw [Real.logb_mul (by norm_num : (8 : ℝ) ≠ 0) hdegree0.ne'] at hh
    have h8 : Real.logb 2 (8 : ℝ) = 3 := by
      rw [show (8 : ℝ) = (2 : ℝ)^3 by norm_num,Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    simpa only [h8] using! hh
  have hOmega := (ActualWreathUniformLocalOrderCost.cardFactors_le_logb
    (Nat.card (Outer D.Simple)) (Nat.card_pos (α := Outer D.Simple)).ne').trans houtLog
  have hrec : (MarkedC4.genRank G : ℝ) ≤ (MarkedC4.genRank D.Simple : ℝ)+
      ArithmeticFunction.cardFactors (Nat.card (Outer D.Simple)) := by
    exact_mod_cast PrimitiveSocleOneFactorOrdinaryRecurrence.genRank_le_simple_add_outer_multiplicity D hk
  change (MarkedC4.genRank G : ℝ) ≤ 9*L+3
  linarith only [hrec,hsRank,hOmega]


theorem g2_linear_log (hk : D.factorCount=1) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) :
    (MarkedC4.genRank G : ℝ) ≤ 9*Real.logb 2 (Nat.card X : ℝ)+3 := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.G2 q,hv⟩
  letI : IsSimpleGroup d.Group := e.symm.isSimpleGroup
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_G2 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
  have hm := TauCetiNativeGTwoFFourLeastIndexSquare.transport_least e ell hell
  have ho := TauCetiNativeGTwoFFourOuterBudget.g2_sufficient_outer_budget q hv ell hm
  have hout : SufficientOuterOrderBudget ell (Nat.card (Outer D.Simple)) := by
    have hc : Nat.card (Outer D.Simple) = Nat.card (Outer d.Group) :=
      Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv
    rw [hc]
    exact ho
  exact from_native D hk .G2 (by decide) d.fixedField
    (e.trans (TauCetiNativeGTwoFFourOuterBudget.g2EquivAdjoint q hv d.fixedField hK))
    ell hell hout

theorem g2_genRank_le_ceiling (hk : D.factorCount=1) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩)
    (hn : 256 ≤ Nat.card X) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  have hh := g2_linear_log D hk q hv e
  have ht := NineLinearLogOrdinaryGeneratorTail.aggregate_le (Nat.card X) hn
  have hr := (hh.trans ht).trans
    (Nat.le_ceil ((Nat.card X:ℝ)/Real.sqrt (Real.logb 2 (Nat.card X:ℝ))))
  change (MarkedC4.genRank G:ℝ) ≤ (traceyPermutationGeneratorCeiling (Nat.card X):ℝ) at hr
  exact_mod_cast hr

theorem f4_linear_log (hk : D.factorCount=1) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) :
    (MarkedC4.genRank G : ℝ) ≤ 9*Real.logb 2 (Nat.card X : ℝ)+3 := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q,hv⟩
  letI : IsSimpleGroup d.Group := e.symm.isSimpleGroup
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
  have hm := TauCetiNativeGTwoFFourLeastIndexSquare.transport_least e ell hell
  have ho := TauCetiNativeGTwoFFourOuterBudget.f4_sufficient_outer_budget q hv ell hm
  have hout : SufficientOuterOrderBudget ell (Nat.card (Outer D.Simple)) := by
    have hc : Nat.card (Outer D.Simple) = Nat.card (Outer d.Group) :=
      Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv
    rw [hc]
    exact ho
  exact from_native D hk .F4 (by decide) d.fixedField
    (e.trans (TauCetiNativeGTwoFFourOuterBudget.f4EquivAdjoint q hv d.fixedField hK))
    ell hell hout

theorem f4_genRank_le_ceiling (hk : D.factorCount=1) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩)
    (hn : 256 ≤ Nat.card X) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) := by
  have hh := f4_linear_log D hk q hv e
  have ht := NineLinearLogOrdinaryGeneratorTail.aggregate_le (Nat.card X) hn
  have hr := (hh.trans ht).trans
    (Nat.le_ceil ((Nat.card X:ℝ)/Real.sqrt (Real.logb 2 (Nat.card X:ℝ))))
  change (MarkedC4.genRank G:ℝ) ≤ (traceyPermutationGeneratorCeiling (Nat.card X):ℝ) at hr
  exact_mod_cast hr

end SymmetricSubgroupAsymptotics.NativeGTwoFFourOneFactorOrdinaryTail
