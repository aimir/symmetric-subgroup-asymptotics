import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.SylowNormalizerPairTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.SolubleSylowNormalizerPrime
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HeisLocalNormalizerConjugates

/-! Transport of a soluble Sylow normalizer that generates with one conjugate, stated through
a join, along a group isomorphism. This is the helper `of_join` of the reviewed five-row
packet `Five_normalizer_rows_presentation_helper_successor_SOURCE_ONLY_20261031`, made public
so that each row can live in its own module. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SylowNormalizerJoinRow
open SolubleSylowNormalizerGeneration

theorem of_join {G H : Type*} [Group G] [Group H] [Finite G]
    {p : ℕ} [Fact p.Prime] (e : G ≃* H)
    (h : ∃ P : Sylow p G, Group.IsSolvable (Subgroup.normalizer (P : Set G)) ∧
      ∃ g : G, Subgroup.normalizer (P : Set G) ⊔
        (Subgroup.normalizer (P : Set G)).map (MulAut.conj g).toMonoidHom = ⊤) :
    SolubleSylowNormalizerPrime H p := by
  obtain ⟨P, hs, g, hg⟩ := h
  obtain ⟨Q, ht, k, hk⟩ := SylowNormalizerPairTransport.map e P hs g hg
  refine ⟨Fact.out, Q, k, ?_, ?_⟩
  · exact HeisLocalNormalizerConjugates.legacy_solvable_iff.mpr ht
  · simpa only [Subgroup.closure_union, Subgroup.closure_eq] using hk

end SymmetricSubgroupAsymptotics.SylowNormalizerJoinRow
