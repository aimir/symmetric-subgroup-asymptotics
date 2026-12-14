import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.SylowNormalizerTwoOvergroups

/-! Additive API layer over the existing checked generic theorem.
The original module and all its public declarations remain unchanged. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SylowNormalizerTwoOvergroupsJoin

theorem exists_normalizer_join_conjugate_eq_top
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (A B : Subgroup G)
    (hNA : Subgroup.normalizer (P : Set G) ≤ A)
    (hNB : Subgroup.normalizer (P : Set G) ≤ B) (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hover : ∀ Y : Subgroup G, Subgroup.normalizer (P : Set G) ≤ Y →
      Y = Subgroup.normalizer (P : Set G) ∨ Y = A ∨ Y = B ∨ Y = ⊤) :
    ∃ g : G, Subgroup.normalizer (P : Set G) ⊔
      (Subgroup.normalizer (P : Set G)).map (MulAut.conj g).toMonoidHom = ⊤ := by
  obtain ⟨g, hg⟩ := SylowNormalizerTwoOvergroups.conjugates_generate P A B hNA hNB hA hB hover
  exact ⟨g, by simpa only [Subgroup.closure_union, Subgroup.closure_eq] using hg⟩

end SymmetricSubgroupAsymptotics.SylowNormalizerTwoOvergroupsJoin
