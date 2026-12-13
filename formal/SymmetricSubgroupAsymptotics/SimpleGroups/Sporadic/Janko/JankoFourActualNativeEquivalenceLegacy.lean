import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.UpstreamJankoFourNativeEquivalence
import SymmetricSubgroupAsymptotics.External.CFSG.Models.Presentations.J4

/-! Legacy-side quotient equality uses only exposed literal relation data.
All actual TauCeti unfolding occurs in the upstream-only NEW leaves. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.JankoFourActualNativeEquivalenceLegacy

private def quotientEquiv {α : Type*} {s t : Set (FreeGroup α)} (h : s = t) :
    PresentedGroup s ≃* PresentedGroup t := by
  subst t
  exact MulEquiv.refl _

def equiv : CFSG.Models.Presentations.J4.Model ≃* CFSG.Blueprint.NativeSporadic.J4 :=
  (quotientEquiv (show {w | w ∈ CFSG.Models.Presentations.J4.relators} =
    {w | w ∈ UpstreamSporadicPresentationRows.J4.literalRelators} from rfl)).trans
      UpstreamJankoFourNativeEquivalence.j4.symm

end SymmetricSubgroupAsymptotics.JankoFourActualNativeEquivalenceLegacy
