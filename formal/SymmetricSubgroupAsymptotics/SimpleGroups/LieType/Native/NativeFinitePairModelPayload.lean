import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.CFSGNativeFiniteSporadicData
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeJTwoBinaryGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeJTwoOrdinaryConsumers
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeRuBinaryGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeRuNumerical
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeThompsonNumerical
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFinitePairCoreFacts
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGFiniteFamilyGeneration
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFinitePairBoundedSharp

/-! Constructed native payloads, not additional classifier premises.
Every record field is filled below from an actual proof on that carrier. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeFinitePairModelPayload
open PrimitiveSocleRawStructure CFSGReduction TraceyStrictlySmallerTransitiveActions
open CFSGNativeFiniteSporadicData

instance finiteModel (j : Index) : Finite (Model j) := by
  cases j with
  | j2 => exact CFSG.Sporadic.J2.fam_j2_simplicity.1
  | ru => exact CFSG.Sporadic.Ru.fam_ru_simplicity.1
  | th =>
    change Finite CFSG.Blueprint.NativeSporadic.Th
    exact Nat.finite_of_card_ne_zero (by rw [CFSG.Sporadic.Th.card_nativeTh_kernel]; norm_num)

structure Payload (M : Type) [Group M] : Prop where
  goodSylow : ∃ p, GoodSylowPrime M p
  pair : CFSGGeneration.TwoGenerated M
  sufficientIndex : ∀ ell, LeastProperIndex M ell →
    ell ^ 2 < Nat.card M ∧ SufficientOuterOrderBudget ell (Nat.card (Outer M))
  leastIndexThirteen : ∀ ell, LeastProperIndex M ell → 13 ≤ ell

theorem payload (j : Index) : Payload (Model j) := by
  cases j with
  | j2 =>
    exact ⟨⟨2,NativeJTwoBinaryGoodSylow.goodSylowPrime⟩,
      NativeJTwoOrdinaryConsumers.twoGenerated,NativeJTwoSufficientIndex.sufficient_index,
      fun ell hell => (by decide : 13 ≤ 27).trans
        (NativeJTwoOrdinaryConsumers.least_index_ge_twentySeven ell hell)⟩
  | ru =>
    exact ⟨⟨2,NativeRuBinaryGoodSylow.goodSylowPrime⟩,
      NativeFinitePairCoreFacts.ru_pair,NativeRuNumerical.sufficient_index,
      fun ell hell => (by decide : 13 ≤ 29).trans
        (NativeRuNumerical.least_index_ge_twentyNine ell hell)⟩
  | th =>
    exact ⟨⟨19,NativeThompsonGoodSylowNineteen.goodSylowPrime⟩,
      NativeFinitePairCoreFacts.th_pair,NativeThompsonNumerical.sufficient_index,
      fun ell hell => (by decide : 13 ≤ 31).trans
        (NativeThompsonNumerical.least_index_ge_thirtyOne ell hell)⟩

theorem goodSylow (j : Index) : ∃ p, GoodSylowPrime (Model j) p := (payload j).goodSylow

theorem sufficient_index (j : Index) (ell : ℕ) (hell : LeastProperIndex (Model j) ell) :
    ell ^ 2 < Nat.card (Model j) ∧ SufficientOuterOrderBudget ell (Nat.card (Outer (Model j))) :=
  (payload j).sufficientIndex ell hell

theorem rank_le_two (j : Index) : MarkedC4.genRank (Model j) ≤ 2 := by
  obtain ⟨S,hS,hc⟩ := (payload j).pair
  exact (MarkedC4.genRank_le hS).trans hc

theorem aut_card_le_square (j : Index) :
    Nat.card (Model j ≃* Model j) ≤ Nat.card (Model j) ^ 2 := by
  obtain ⟨S,hS,hc⟩ := (payload j).pair
  exact CFSGGeneration.aut_card_le_pow_of_generators S hS hc

theorem soluble_plus_one (j : Index) :
    ∃ (N : Subgroup (Model j)) (g : Model j), Group.IsSolvable N ∧
      Subgroup.closure (({g} : Set (Model j)) ∪ N) = ⊤ := by
  exact NativeFinitePairCoreFacts.soluble_plus_one_of_goodSylow (goodSylow j)

section Actual
variable {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (D : NonaffineData G X) (j : Index) (e : D.Simple ≃* Model j)
include D j e

theorem degree_ge_thirteen : 13 ≤ Nat.card X := by
  obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
  exact ((payload j).leastIndexThirteen ell (leastProperIndex_of_mulEquiv e ell hell)).trans
    (PrimitiveSocleLeastIndexDegreeComparison.least_index_le_degree D ell hell)

theorem boundedSharp (hn : Nat.card X ≤ 24) :
    MarkedC4.genRank G ≤ TraceySharpHalfDegreeNumerics.sharpFloor (Nat.card X) :=
  NativeFinitePairBoundedSharp.from_pair D e (payload j).pair
    (payload j).sufficientIndex (payload j).leastIndexThirteen hn

variable [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X]
theorem primitive (hbelow : SmallerTransitiveRankBound (Nat.card X)) :
    MarkedC4.genRank G ≤ traceyPermutationGeneratorCeiling (Nat.card X) :=
  NativeFinitePairOrdinary.primitive_from_pair D e (payload j).pair
    (payload j).sufficientIndex hbelow
end Actual

theorem block {n : ℕ} (J : Subgroup (Equiv.Perm (Fin n)))
    [MulAction.IsPretransitive J (Fin n)] {x₀ : Fin n}
    (B : OriginalMinimalBlock (A := J) x₀) [Fintype B.Points]
    (D : NonaffineData B.Component B.Fibre) (j : Index) (e : D.Simple ≃* Model j)
    (i : B.Points) (hbelow : SmallerTransitiveRankBound n) :
    MarkedC4.genRank J ≤ traceyPermutationGeneratorCeiling n :=
  NativeFinitePairOrdinary.block_from_pair J B D e (payload j).pair
    (payload j).sufficientIndex (payload j).leastIndexThirteen i hbelow
end SymmetricSubgroupAsymptotics.NativeFinitePairModelPayload
