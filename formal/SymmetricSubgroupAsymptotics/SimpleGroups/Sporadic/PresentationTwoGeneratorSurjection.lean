import CFSG.Sporadic.Bridge.TwoGen

/-! Thin generic extraction of the surjectivity argument already used by
upstream TwoGen. All tactics run on an abstract group, not actual matrices. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.PresentationTwoGeneratorSurjection
open TauCeti CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
theorem surjective {G : Type*} [Group G] (P : GroupPresentation)
    (hP : P.generatorCount = 2) (x y : G)
    (hclosure : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hrel : ∀ v ∈ P.relatorLetters, wordProd (img2 x y) v = 1) :
    Function.Surjective (presHom P (img2 x y) hrel) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hclosure, Subgroup.closure_le]
  rintro g (h | h)
  · exact ⟨presGen P 0, by
      rw [presHom_presGen P (img2 x y) hrel (by omega), h]
      simp [img2]⟩
  · rw [Set.mem_singleton_iff] at h
    exact ⟨presGen P 1, by
      rw [presHom_presGen P (img2 x y) hrel (by omega), h]
      simp [img2]⟩
end SymmetricSubgroupAsymptotics.PresentationTwoGeneratorSurjection
