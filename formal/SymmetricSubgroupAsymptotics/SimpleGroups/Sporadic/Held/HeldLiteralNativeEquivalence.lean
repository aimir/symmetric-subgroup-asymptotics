module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeldLiteralPresentationUpper
public import CFSG.Sporadic.He
public import CFSG.Sporadic.Bridge.TwoGen
public import Certificates.Certificate9210
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Held
public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HeldLiteralNativeEquivalence
open TauCeti CFSG.Sporadic.Bridge.TwoGen

/-- Same actual native group and literal two-generator He presentation;
no global SporadicName registry or name-definitional bridge. -/
def nativeToLiteral : CFSG.Blueprint.NativeSporadic.He ≃* Sporadic.hePresentation.Group := by
  letI : Finite Sporadic.hePresentation.Group := HeldLiteralPresentationUpper.he.1
  let e := Classical.choice (nonempty_mulEquiv_of_closure Sporadic.hePresentation
    HeldLiteralPresentationUpper.gens_eq CFSG.Sporadic.He.closure_ab
    Certificates.certificate9210 HeldLiteralPresentationUpper.he.2
    (le_of_eq CFSG.Sporadic.He.card_J.symm))
  exact CFSG.Sporadic.He.heEquivJ.trans e
end SymmetricSubgroupAsymptotics.HeldLiteralNativeEquivalence
