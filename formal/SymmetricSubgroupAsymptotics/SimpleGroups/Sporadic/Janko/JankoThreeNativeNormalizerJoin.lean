import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.SylowNormalizerTwoOvergroupsJoin
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.J3CoverA6
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.JankoThreeNativeLocalData

/-! Source-only application to the actual matrix-unit J3.  Solubility is for
the FULL normalizer of an actual Sylow 3 subgroup.  No historical-model
recognition or generation premise is introduced. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.JankoThreeNativeNormalizerJoin

abbrev Model := CFSG.Blueprint.NativeSporadic.J3

theorem local_data (P : Sylow 3 Model) :
    IsCoatom (Subgroup.normalizer (P : Set Model)) ∧
      Group.IsSolvable (Subgroup.normalizer (P : Set Model)) :=
  JankoThreeNativeLocalData.local_data P

theorem installation :
    ∃ P : Sylow 3 Model,
      Group.IsSolvable (Subgroup.normalizer (P : Set Model)) ∧
        ∃ g : Model, Subgroup.normalizer (P : Set Model) ⊔
          (Subgroup.normalizer (P : Set Model)).map
            (MulAut.conj g).toMonoidHom = ⊤ := by
  letI : Finite Model := CFSG.Sporadic.J3.fam_j3_simplicity.1
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 3 Model := default
  obtain ⟨hmax, hsol⟩ := local_data P
  let N := Subgroup.normalizer (P : Set Model)
  obtain ⟨g, hg⟩ :=
    SylowNormalizerTwoOvergroupsJoin.exists_normalizer_join_conjugate_eq_top
      P N N le_rfl le_rfl hmax.ne_top hmax.ne_top (by
        intro Y hY
        rcases hmax.le_iff.1 hY with htop | heq
        · exact Or.inr (Or.inr (Or.inr htop))
        · exact Or.inl heq)
  exact ⟨P, hsol, g, hg⟩

end SymmetricSubgroupAsymptotics.JankoThreeNativeNormalizerJoin
