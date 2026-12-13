import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFinitePairModelPayload
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.CFSGNativeGTwoFFourCarrierData
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeGTwoTwoGeneration
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeFFourTwoGenerationExceptTwo
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeGTwoFFourSolubleGeneration
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeGTwoFFourLeastIndexSquare
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.TauCetiNativeFFourFieldTwoAllFactorCoarse

/-! Native backend branch installers. Every model is the actual validated
TauCeti carrier. No classification, generation, or numerical callback is a field.
F4(2) rank-two is intentionally not among the installed conclusions. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGNativeGTwoFFourConsumerInstallers
open PrimitiveSocleRawStructure CFSGReduction


theorem goodSylow (i : Index) : ∃ p, GoodSylowPrime (Model i) p := by
  cases i with
  | finite j => exact NativeFinitePairModelPayload.goodSylow j
  | g2 q hv => exact ⟨q.p, TauCetiNativeGTwoFFourGoodSylow.nativeGTwo_goodSylowPrime q hv⟩
  | f4 q hv => exact ⟨q.p, TauCetiNativeGTwoFFourGoodSylow.nativeFFour_goodSylowPrime q hv⟩

theorem soluble_plus_one (i : Index) :
    ∃ (N : Subgroup (Model i)) (g : Model i), Group.IsSolvable N ∧
      Subgroup.closure (({g} : Set (Model i)) ∪ N) = ⊤ := by
  cases i with
  | finite j => exact NativeFinitePairModelPayload.soluble_plus_one j
  | g2 q hv => exact TauCetiNativeGTwoFFourSolubleGeneration.g2_soluble_plus_one q hv
  | f4 q hv => exact TauCetiNativeGTwoFFourSolubleGeneration.f4_soluble_plus_one q hv

theorem sufficient_index (i : Index) [IsSimpleGroup (Model i)]
    (ell : ℕ) (hell : LeastProperIndex (Model i) ell) :
    ell^2 < Nat.card (Model i) ∧
      SufficientOuterOrderBudget ell (Nat.card (Outer (Model i))) := by
  cases i with
  | finite j => exact NativeFinitePairModelPayload.sufficient_index j ell hell
  | g2 q hv =>
    letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) :=
      ‹IsSimpleGroup (Model (.g2 q hv))›
    exact TauCetiNativeGTwoFFourLeastIndexSquare.g2_sufficient_index q hv ell hell
  | f4 q hv =>
    letI : IsSimpleGroup (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) :=
      ‹IsSimpleGroup (Model (.f4 q hv))›
    exact TauCetiNativeGTwoFFourLeastIndexSquare.f4_sufficient_index q hv ell hell

/-- A real ordinary-rank field, including F4(2), for weak-rank/Aut counting.
It deliberately is not the universal rank-two field. -/
theorem genRank_le_eight (i : Index) : MarkedC4.genRank (Model i) ≤ 8 := by
  cases i with
  | finite j => exact (NativeFinitePairModelPayload.rank_le_two j).trans (by decide)
  | g2 q hv => exact (TauCetiNativeGTwoTwoGeneration.genRank_le_two q hv).trans (by decide)
  | f4 q hv =>
    by_cases hq : 3 ≤ q.card
    · exact (TauCetiNativeFFourTwoGenerationExceptTwo.genRank_le_two q hv hq).trans (by decide)
    · let d : TauCeti.ValidLieTypeIndex := ⟨.F4 q, hv⟩
      have hK : Nat.card d.fixedField = q.card :=
        d.card_fixedField.trans (TauCeti.LieTypeIndex.fieldOrder_F4 q)
      letI : Finite d.fixedField := Nat.finite_of_card_ne_zero (by
        rw [hK, TauCeti.PrimePower.card_def]
        exact pow_ne_zero _ q.prime_p.ne_zero)
      have h2 : Nat.card d.fixedField = 2 := by have hh := Finite.one_lt_card (α := d.fixedField); omega
      let e := TauCetiNativeGTwoFFourOuterBudget.f4EquivAdjoint q hv d.fixedField hK
      letI := CFSG.LieType.Chevalley.finite_modGL (τ := CFSG.Blueprint.Chevalley.Tag.F4) (K := d.fixedField)
      letI : Finite d.Group := Finite.of_equiv _ e.symm.toEquiv
      change MarkedC4.genRank d.Group ≤ 8
      rw [CoprimeNilpotentProductGenerators.genRank_mulEquiv e]
      exact NativeFFourFieldTwoOrdinaryCoarse.genRank_le_eight d.fixedField h2

end SymmetricSubgroupAsymptotics.CFSGNativeGTwoFFourConsumerInstallers
