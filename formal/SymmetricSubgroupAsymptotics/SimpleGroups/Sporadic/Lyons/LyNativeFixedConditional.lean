module
public import CFSG.Sporadic.Ly.SeedGroup
public import CFSG.Blueprint.MatrixSeedIdentification
public import CFSG.Sporadic.Bridge.HomSurj
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Lyons
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all CFSG.Blueprint.NativeSporadic
public section
namespace SymmetricSubgroupAsymptotics.LyNativeFixedConditional
open CFSG.Sporadic.Ly

noncomputable def nativeEquiv_of_dets (hA : sA.det ≠ 0) (hB : sB.det ≠ 0) :
    CFSG.Blueprint.NativeSporadic.Ly ≃* JS :=
  (CFSG.Blueprint.NativeSporadic.matrixSeedEquiv 5 111 (by decide) sA sB hA hB).trans
    (MulEquiv.subgroupCongr (by
      apply congrArg Subgroup.closure
      ext g
      change (g = Matrix.GeneralLinearGroup.mkOfDetNeZero sA hA ∨
        g = Matrix.GeneralLinearGroup.mkOfDetNeZero sB hB) ↔
        ((g : Matrix (Fin 111) (Fin 111) (ZMod 5)) = sA ∨
         (g : Matrix (Fin 111) (Fin 111) (ZMod 5)) = sB)
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (h | h)
        · exact Or.inl (Units.ext h)
        · exact Or.inr (Units.ext h)))

private theorem fixed_presentation_defeq : TauCeti.SporadicName.Ly.presentation =
    TauCeti.Sporadic.Lyons.presentation := rfl

theorem fixed_presentation : TauCeti.SporadicName.Ly.presentation =
    TauCeti.Sporadic.Lyons.presentation := fixed_presentation_defeq

noncomputable def fixedCarrierEquiv : TauCeti.SporadicName.Ly.Group ≃*
    TauCeti.Sporadic.Lyons.presentation.Group := by
  change TauCeti.SporadicName.Ly.presentation.Group ≃* TauCeti.Sporadic.Lyons.presentation.Group
  rw [fixed_presentation]

theorem card_lower_of_dvd (hdiv : 51765179004000000 ∣ Nat.card JS) :
    51765179004000000 ≤ Nat.card JS := Nat.le_of_dvd Nat.card_pos hdiv

theorem native_fixed (hA : sA.det ≠ 0) (hB : sB.det ≠ 0)
    (hdiv : 51765179004000000 ∣ Nat.card JS)
    (hom : ∃ φ : TauCeti.Sporadic.Lyons.presentation.Group →*
      GL (Fin 111) (ZMod 5), JS ≤ φ.range)
    (bound : Finite TauCeti.SporadicName.Ly.Group ∧
      Nat.card TauCeti.SporadicName.Ly.Group ≤ 51765179004000000) :
    Nonempty (CFSG.Blueprint.NativeSporadic.Ly ≃* TauCeti.SporadicName.Ly.Group) := by
  let : Finite TauCeti.SporadicName.Ly.Group := bound.1
  obtain ⟨φ, hφ⟩ := hom
  let ψ := φ.comp fixedCarrierEquiv.toMonoidHom
  have hj : JS ≤ ψ.range := by
    intro g hg
    obtain ⟨x, hx⟩ := hφ hg
    refine ⟨fixedCarrierEquiv.symm x, ?_⟩
    change φ (fixedCarrierEquiv (fixedCarrierEquiv.symm x)) = g
    rw [MulEquiv.apply_symm_apply]
    exact hx
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.nonempty_mulEquiv_of_le_range ψ hj bound.2
    (card_lower_of_dvd hdiv)
  exact ⟨(nativeEquiv_of_dets hA hB).trans e⟩
end SymmetricSubgroupAsymptotics.LyNativeFixedConditional
end
