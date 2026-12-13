import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoOriginalNativeEquivalenceOfSimple
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoTwentyThreeNormalizerPair

/-! ONLY the original Co2 row. Source simplicity is exactly the existing
callback's premise; every Sylow/normalizer/generation field comes from the
checked actual-native endpoint. No other sporadic fixture is imported. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoTwoOriginalNormalizerTwentyThree
abbrev Model := CFSG.Models.Presentations.Co2.Model

theorem original_join [IsSimpleGroup Model] :
    ∃ P : Sylow 23 Model,
      Group.IsSolvable (Subgroup.normalizer (P : Set Model)) ∧
        ∃ g : Model, Subgroup.normalizer (P : Set Model) ⊔
          (Subgroup.normalizer (P : Set Model)).map
            (MulAut.conj g).toMonoidHom = ⊤ := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  letI : Finite CFSG.Blueprint.NativeSporadic.Co2 := CFSG.Sporadic.Co2.fam_co2_simplicity.1
  obtain ⟨P, hs, g, hg⟩ := CoTwoTwentyThreeNormalizerPair.actual_native
  exact SylowNormalizerPairTransport.map
    (G := CFSG.Blueprint.NativeSporadic.Co2) (H := Model) (p := 23)
    CoTwoOriginalNativeEquivalenceOfSimple.equiv.symm P hs g hg

theorem original_closure [IsSimpleGroup Model] :
    ∃ P : Sylow 23 Model,
      Group.IsSolvable (Subgroup.normalizer (P : Set Model)) ∧
        ∃ g : Model, Subgroup.closure
          (((Subgroup.normalizer (P : Set Model)) : Set Model) ∪
            ((Subgroup.normalizer (P : Set Model)).map
              (MulAut.conj g).toMonoidHom : Set Model)) = ⊤ := by
  obtain ⟨P, hs, g, hg⟩ := original_join
  exact ⟨P, hs, g, by simpa only [Subgroup.closure_union, Subgroup.closure_eq] using hg⟩
end SymmetricSubgroupAsymptotics.CoTwoOriginalNormalizerTwentyThree
