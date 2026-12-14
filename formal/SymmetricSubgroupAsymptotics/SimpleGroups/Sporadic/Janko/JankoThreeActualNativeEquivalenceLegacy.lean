import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.UpstreamJankoThreeNativeEquivalence
import SymmetricSubgroupAsymptotics.External.CFSG.Models.Presentations.J3

/-! Legacy consumer of the actual upstream J3 equivalence. This narrow leaf
imports no other sporadic native equivalence or classifier theorem. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.JankoThreeActualNativeEquivalenceLegacy

private def quotientEquiv {α : Type*} {s t : Set (FreeGroup α)} (h : s = t) :
    PresentedGroup s ≃* PresentedGroup t := by
  subst t
  exact MulEquiv.refl _

/-- The literal old J3 carrier, with no simplicity/finite-order premise. -/
def equiv : CFSG.Models.Presentations.J3.Model ≃* CFSG.Blueprint.NativeSporadic.J3 :=
  (quotientEquiv (show {w | w ∈ CFSG.Models.Presentations.J3.relators} =
    {w | w ∈ UpstreamSporadicPresentationRows.J3.literalRelators} from rfl)).trans
      UpstreamJankoThreeNativeEquivalence.j3.symm

end SymmetricSubgroupAsymptotics.JankoThreeActualNativeEquivalenceLegacy
