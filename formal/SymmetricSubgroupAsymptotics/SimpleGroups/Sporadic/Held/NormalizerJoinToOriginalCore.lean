import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.SylowNormalizerPairTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.SolubleSylowNormalizerPrime

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NormalizerJoinToOriginalCore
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
  · exact ht
  · simpa only [Subgroup.closure_union, Subgroup.closure_eq] using hk

end SymmetricSubgroupAsymptotics.NormalizerJoinToOriginalCore
