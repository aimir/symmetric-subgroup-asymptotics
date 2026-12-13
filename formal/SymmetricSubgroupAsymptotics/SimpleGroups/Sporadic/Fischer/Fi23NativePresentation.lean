module
public import CFSG.Sporadic.Bridge.Fi23Surj
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Fi23NativePresentation
open TauCeti
private theorem presentation_eq : SporadicName.Fi23.presentation = Sporadic.fi23Presentation := rfl

def equiv : CFSG.Blueprint.NativeSporadic.Fi23 ≃* Sporadic.fi23Presentation.Group := by
  rw [← presentation_eq]
  exact Classical.choice CFSG.Sporadic.Bridge.Fi23.nonempty_mulEquiv
end SymmetricSubgroupAsymptotics.Fi23NativePresentation
