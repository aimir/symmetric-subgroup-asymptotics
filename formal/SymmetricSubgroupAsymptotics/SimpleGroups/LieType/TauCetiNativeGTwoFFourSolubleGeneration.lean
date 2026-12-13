import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiNativeGTwoFFourGoodSylow
import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSemisimpleSolubleGeneration

/-! Genuine native soluble-plus-one generation. This field does not require
ordinary two-generation, including for F4 over the field of two elements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourSolubleGeneration
open CFSGReduction

private theorem from_good {G : Type} [Group G] (p : ℕ) (h : GoodSylowPrime G p) :
    ∃ (N : Subgroup G) (g : G), Group.IsSolvable N ∧
      Subgroup.closure (({g} : Set G) ∪ N) = ⊤ := by
  let hh : ∃ p, GoodSylowPrime G p := ⟨p, h⟩
  obtain ⟨g, hg⟩ := chosenSolubleNormalizer_two_conjugates G hh
  exact ⟨chosenSolubleNormalizer G hh, g,
    chosenSolubleNormalizer_soluble G hh,
    one_extra_generator_of_two_conjugates _ g hg⟩

theorem g2_soluble_plus_one (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid) :
    ∃ (N : Subgroup (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩))
      (g : TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩), Group.IsSolvable N ∧
      Subgroup.closure (({g} : Set _) ∪ N) = ⊤ :=
  from_good q.p (TauCetiNativeGTwoFFourGoodSylow.nativeGTwo_goodSylowPrime q hv)

theorem f4_soluble_plus_one (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid) :
    ∃ (N : Subgroup (TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩))
      (g : TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩), Group.IsSolvable N ∧
      Subgroup.closure (({g} : Set _) ∪ N) = ⊤ :=
  from_good q.p (TauCetiNativeGTwoFFourGoodSylow.nativeFFour_goodSylowPrime q hv)

end SymmetricSubgroupAsymptotics.TauCetiNativeGTwoFFourSolubleGeneration
