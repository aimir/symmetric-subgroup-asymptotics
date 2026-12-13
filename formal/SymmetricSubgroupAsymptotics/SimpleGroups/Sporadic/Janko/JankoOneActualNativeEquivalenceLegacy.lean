import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.UpstreamJankoOneNativeEquivalence
import SymmetricSubgroupAsymptotics.External.CFSG.Models.Presentations.J1

/-! Legacy-side quotient equality uses only exposed literal relation data.
All actual TauCeti unfolding occurs in the upstream-only NEW leaves. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.JankoOneActualNativeEquivalenceLegacy

private def quotientEquiv {α : Type*} {s t : Set (FreeGroup α)} (h : s = t) :
    PresentedGroup s ≃* PresentedGroup t := by
  subst t
  exact MulEquiv.refl _

def equiv : CFSG.Models.Presentations.J1.Model ≃* CFSG.Blueprint.NativeSporadic.J1 :=
  (quotientEquiv (show {w | w ∈ CFSG.Models.Presentations.J1.relators} =
    {w | w ∈ JankoOneOriginalLiteralRowFacet.J1.literalRelators} from rfl)).trans
      UpstreamJankoOneNativeEquivalence.j1.symm

end SymmetricSubgroupAsymptotics.JankoOneActualNativeEquivalenceLegacy
