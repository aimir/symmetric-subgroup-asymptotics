module
public import CFSG.Sporadic.HN.Commutant
public import Certificates.Data.CFSGNative.HN.Data
public import CFSG.Sporadic.Bridge.HomSurj
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all CFSG.Blueprint.NativeSporadic
public section
set_option maxRecDepth 400000
namespace SymmetricSubgroupAsymptotics.HNNativeFixedConditional
open CFSG.Sporadic.F5
local notation "D" => CFSG.Sporadic.HN.Native.hnData

noncomputable def nativeEquiv_of_powers (hA : mA D ^ 2 = 1) (hB : mB D ^ 3 = 1) :
    CFSG.Blueprint.NativeSporadic.HN ≃* J D := seedEquiv' (by decide) hA hB

private theorem fixed_presentation_defeq : TauCeti.SporadicName.HN.presentation =
    TauCeti.Sporadic.hnPresentation := rfl

theorem fixed_presentation : TauCeti.SporadicName.HN.presentation =
    TauCeti.Sporadic.hnPresentation := fixed_presentation_defeq

noncomputable def fixedCarrierEquiv :
    TauCeti.SporadicName.HN.Group ≃* TauCeti.Sporadic.hnPresentation.Group := by
  change TauCeti.SporadicName.HN.presentation.Group ≃* TauCeti.Sporadic.hnPresentation.Group
  rw [fixed_presentation]

theorem card_lower_of_dvd (hdiv : 273030912000000 ∣ Nat.card (J D)) :
    273030912000000 ≤ Nat.card (J D) := Nat.le_of_dvd Nat.card_pos hdiv

theorem native_fixed (hA : mA D ^ 2 = 1) (hB : mB D ^ 3 = 1)
    (hdiv : 273030912000000 ∣ Nat.card (J D))
    (hom : ∃ φ : TauCeti.Sporadic.hnPresentation.Group →*
      GL (Fin (D).d) (ZMod 5), J D ≤ φ.range)
    (bound : Finite TauCeti.SporadicName.HN.Group ∧
      Nat.card TauCeti.SporadicName.HN.Group ≤ 273030912000000) :
    Nonempty (CFSG.Blueprint.NativeSporadic.HN ≃* TauCeti.SporadicName.HN.Group) := by
  let : Finite TauCeti.SporadicName.HN.Group := bound.1
  obtain ⟨φ, hφ⟩ := hom
  let ψ := φ.comp fixedCarrierEquiv.toMonoidHom
  have hj : J D ≤ ψ.range := by
    intro g hg
    obtain ⟨x, hx⟩ := hφ hg
    refine ⟨fixedCarrierEquiv.symm x, ?_⟩
    change φ (fixedCarrierEquiv (fixedCarrierEquiv.symm x)) = g
    rw [MulEquiv.apply_symm_apply]
    exact hx
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.nonempty_mulEquiv_of_le_range ψ hj bound.2 (card_lower_of_dvd hdiv)
  exact ⟨(nativeEquiv_of_powers hA hB).trans e⟩
end SymmetricSubgroupAsymptotics.HNNativeFixedConditional
end
