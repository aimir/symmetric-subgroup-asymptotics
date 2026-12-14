import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.CFSGNativeGTwoFFourConsumerInstallers
import SymmetricSubgroupAsymptotics.Primitive.PrimitiveSimplePolylogRankTools
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGFiniteFamilyGeneration

/-! Actual native branches enter the LMM infinite packet, not a new finite
menu. Rank eight is enough; no universal rank-two property is introduced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeGTwoFFourRankBudgets
open PrimitiveSocleRawStructure
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (D : NonaffineData G X) (j : CFSGNativeGTwoFFourConsumerInstallers.Index)
    (e : D.Simple ≃* CFSGNativeGTwoFFourConsumerInstallers.Model j)

include D j e

theorem simple_rank_le_eight : MarkedC4.genRank D.Simple ≤ 8 := by
  letI : Finite (CFSGNativeGTwoFFourConsumerInstallers.Model j) :=
    Finite.of_equiv D.Simple e.toEquiv
  rw [CoprimeNilpotentProductGenerators.genRank_mulEquiv e]
  exact CFSGNativeGTwoFFourConsumerInstallers.genRank_le_eight j

theorem factor_packet (ell : ℕ) (hell : LeastProperIndex D.Simple ell) :
    ell^2 < Nat.card D.Simple ∧ SufficientOuterOrderBudget ell (Nat.card (Outer D.Simple)) := by
  letI : IsSimpleGroup (CFSGNativeGTwoFFourConsumerInstallers.Model j) := e.symm.isSimpleGroup
  exact CFSGReduction.sufficientSimpleIndexBounds_of_mulEquiv e
    (CFSGNativeGTwoFFourConsumerInstallers.sufficient_index j) ell hell

theorem simple_rank_polylog (ell : ℕ) (hell : LeastProperIndex D.Simple ell) :
    (MarkedC4.genRank D.Simple : ℝ) ≤ 12*(Real.logb 2 (ell : ℝ))^2+1 := by
  have hell2 : 2 ≤ ell := by
    obtain ⟨H,hH,hi⟩ := hell.1
    have hh := H.one_lt_index_of_ne_top hH
    omega
  have hL : 1 ≤ Real.logb 2 (ell : ℝ) := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2)
      (by norm_num : (0 : ℝ)<2) (by exact_mod_cast hell2 : (2 : ℝ)≤ell)
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2)] using! hh
  have hr : (MarkedC4.genRank D.Simple : ℝ) ≤ 8 := by exact_mod_cast simple_rank_le_eight D j e
  nlinarith only [hL,hr]

theorem aut_card_le_pow_eight :
    Nat.card (D.Simple ≃* D.Simple) ≤ (Nat.card D.Simple)^8 := by
  obtain ⟨S,hcard,hS⟩ := MarkedC4.genRank_spec (G := D.Simple)
  exact CFSGGeneration.aut_card_le_pow_of_generators S hS
    (hcard.le.trans (simple_rank_le_eight D j e))

variable [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]

theorem primitive_rank_polylog :
    (MarkedC4.genRank G : ℝ) ≤ 25*(Real.logb 2 (Nat.card X : ℝ))^2+
      4*Real.logb 2 (Nat.card X : ℝ)+2 := by
  obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
  have hp := factor_packet D j e ell hell
  exact PrimitiveSimplePolylogRankTools.primitive_rank_le_of_simple_packet D ell hell hp.1 hp.2
    (simple_rank_polylog D j e ell hell)

end SymmetricSubgroupAsymptotics.NativeGTwoFFourRankBudgets
