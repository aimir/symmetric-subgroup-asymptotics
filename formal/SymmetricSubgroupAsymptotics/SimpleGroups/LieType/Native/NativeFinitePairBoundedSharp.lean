import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFinitePairOrdinary
import SymmetricSubgroupAsymptotics.GroupTheory.TinyPrimeTopSharpFloorNumerics
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeFinitePairBoundedSharp
open PrimitiveSocleRawStructure TraceySharpHalfDegreeNumerics
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (D : NonaffineData G X)

theorem from_pair {M : Type} [Group M] (e : D.Simple ≃* M)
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

end SymmetricSubgroupAsymptotics.NativeFinitePairBoundedSharp
