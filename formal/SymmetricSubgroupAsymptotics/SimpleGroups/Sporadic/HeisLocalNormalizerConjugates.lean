import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.SylowNormalizerTwoOvergroupsJoin
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.HeisLocal

/-! Full HeisLocal owns normalizer overgroups; HeisLocalEq does NOT.
The generic result needs neither simplicity nor an order comparison: if the
normalizer is already top, generation is immediate; otherwise use its actual
coatom certificate. All finite/simple concrete fixtures remain separate. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HeisLocalNormalizerConjugates
open Subgroup CFSG.AGLEmbeddingD2

theorem of_heisLocal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (h : HeisLocal p (P : Subgroup G)) :
    Group.IsSolvable (normalizer (P : Set G)) ∧
    ∃ g : G, normalizer (P : Set G) ⊔
      (normalizer (P : Set G)).map (MulAut.conj g).toMonoidHom = ⊤ := by
  refine ⟨h.2.2.2.2.2.2.1, ?_⟩
  by_cases htop : normalizer (P : Set G) = ⊤
  · exact ⟨1, by rw [htop]; exact top_sup_eq _⟩
  · apply SylowNormalizerTwoOvergroupsJoin.exists_normalizer_join_conjugate_eq_top P
      (normalizer (P : Set G)) (normalizer (P : Set G)) le_rfl le_rfl htop htop
    intro Y hNY
    rcases h.2.1 Y hNY with hN | hG
    · exact Or.inl hN
    · exact Or.inr (Or.inr (Or.inr hG))

theorem closure_of_heisLocal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (h : HeisLocal p (P : Subgroup G)) :
    Group.IsSolvable (normalizer (P : Set G)) ∧
    ∃ g : G, Subgroup.closure (((normalizer (P : Set G)) : Set G) ∪
      ((normalizer (P : Set G)).map (MulAut.conj g).toMonoidHom : Set G)) = ⊤ := by
  obtain ⟨hsol,g,hg⟩ := of_heisLocal P h
  exact ⟨hsol,g,by simpa only [Subgroup.closure_union,Subgroup.closure_eq] using hg⟩

/-- In4.35 the old predicate name is a definitional alias. Register the
actual Group.IsSolvable class, not an alias, when transporting it. -/
theorem legacy_solvable_iff {G : Type*} [Group G] : IsSolvable G ↔ Group.IsSolvable G :=
  Iff.rfl

theorem legacy_solvable_transport {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (h : IsSolvable G) : IsSolvable H := by
  letI : Group.IsSolvable G := h
  exact Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective

end SymmetricSubgroupAsymptotics.HeisLocalNormalizerConjugates
