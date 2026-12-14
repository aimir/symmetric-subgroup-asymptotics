import SymmetricSubgroupAsymptotics.Assembly.OriginalNativeGTwoFFourOrdinaryStep
import SymmetricSubgroupAsymptotics.GroupTheory.TinyPrimeTopSharpFloorNumerics

/-! Native small-action branch, before any historical pair-family funnel.
Actual rank at most five pays sharpFloor for local degrees13..24; field-two
F4 cannot occur in this band. The original D/e is retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeGTwoFFourBoundedSharp
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (D : NonaffineData G X)

private theorem from_pair {M : Type} [Group M] (e : D.Simple ≃* M)
    (hpair : CFSGGeneration.TwoGenerated M)
    (hpacket : ∀ ell : ℕ, LeastProperIndex M ell →
      ell^2 < Nat.card M ∧ SufficientOuterOrderBudget ell (Nat.card (Outer M)))
    (hmin : ∀ ell : ℕ, LeastProperIndex M ell → 13 ≤ ell)
    (hn : Nat.card X ≤ 24) : MarkedC4.genRank G ≤ sharpFloor (Nat.card X) := by
  letI : Finite M := Finite.of_equiv D.Simple e.toEquiv
  have hs : MarkedC4.genRank D.Simple ≤ 2 := by
    rw [CoprimeNilpotentProductGenerators.genRank_mulEquiv e]
    obtain ⟨S,hS,hc⟩ := hpair
    exact (MarkedC4.genRank_le hS).trans hc
  obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
  have hp := CFSGReduction.sufficientSimpleIndexBounds_of_mulEquiv e hpacket ell hell
  have h13 := (hmin ell (CFSGReduction.leastProperIndex_of_mulEquiv e ell hell)).trans
    (PrimitiveSocleLeastIndexDegreeComparison.least_index_le_degree D ell hell)
  obtain ⟨hk,ho⟩ := PrimitiveSocleDegreeBelowTwentyFiveOuterMultiplicity.factor_and_outer_multiplicity
    D (by omega) ell hell hp.1 hp.2
  have hr := PrimitiveSocleOneFactorOrdinaryRecurrence.genRank_le_simple_add_outer_multiplicity D hk
  have hfive : MarkedC4.genRank G ≤ 5 := by omega
  have hlog : Real.logb 2 (Nat.card X : ℝ) ≤ 5 := by
    have hh := IntegerLogSquareRootCeilingCertificate.log_upper (Nat.card X) 1 5
      (by omega) (by decide) (by simpa using! (show Nat.card X ≤ 32 by omega))
    simpa only [Nat.cast_one,div_one] using! hh
  apply hfive.trans
  exact TinyPrimeTopSharpFloorNumerics.le_sharpFloor_of_square (Nat.card X) 5 5
    (by omega) hlog (by nlinarith only [h13])

theorem g2_genRank_le_sharpFloor (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩)
    (hn : Nat.card X ≤ 24) : MarkedC4.genRank G ≤ sharpFloor (Nat.card X) := by
  letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) := e.symm.isSimpleGroup
  exact from_pair D e (TauCetiNativeGTwoTwoGeneration.twoGenerated q hv)
    (TauCetiNativeGTwoFFourLeastIndexSquare.g2_sufficient_index q hv)
    (NativeGTwoFFourLeastIndexThirteen.actual_g2_least_index q hv) hn

theorem f4_genRank_le_sharpFloor (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid)
    (e : D.Simple ≃* TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩)
    (hn : Nat.card X ≤ 24) : MarkedC4.genRank G ≤ sharpFloor (Nat.card X) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q,hv⟩
  have hK : Nat.card d.fixedField = q.card :=
    d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
  letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
    rw [hK, TauCeti.PrimePower.card_def]
    exact pow_ne_zero _ q.prime_p.ne_zero)
  by_cases hq : q.card=2
  · let ea := e.trans (TauCetiNativeGTwoFFourOuterBudget.f4EquivAdjoint q hv d.fixedField hK)
    letI : IsSimpleGroup (CFSG.Blueprint.Chevalley.adjointGroup .F4 d.fixedField) := ea.symm.isSimpleGroup
    obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
    have h28 := (NativeFFourFieldTwoOrdinaryCoarse.least_index_ge_twenty_eight d.fixedField
      (hK.trans hq) ell (TauCetiNativeGTwoFFourLeastIndexSquare.transport_least ea ell hell)).trans
      (PrimitiveSocleLeastIndexDegreeComparison.least_index_le_degree D ell hell)
    omega
  · have h3 : 3 ≤ q.card := by have hh := Finite.one_lt_card (α := d.fixedField); omega
    letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) := e.symm.isSimpleGroup
    exact from_pair D e (TauCetiNativeFFourTwoGenerationExceptTwo.twoGenerated q hv h3)
      (TauCetiNativeGTwoFFourLeastIndexSquare.f4_sufficient_index q hv)
      (NativeGTwoFFourLeastIndexThirteen.actual_f4_least_index q hv h3) hn

end SymmetricSubgroupAsymptotics.NativeGTwoFFourBoundedSharp
