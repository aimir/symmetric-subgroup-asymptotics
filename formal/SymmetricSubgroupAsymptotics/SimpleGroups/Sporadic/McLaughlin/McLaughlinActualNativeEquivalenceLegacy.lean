import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.McLaughlin.UpstreamMcLaughlinNativeEquivalence
import SymmetricSubgroupAsymptotics.External.CFSG.Models.Presentations.McL

/-! Legacy side of the exact original-presentation/actual-native transport.
No simplicity, finite-order, recognition or surjectivity premise is supplied. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.McLaughlinActualNativeEquivalenceLegacy

private def quotientEquiv {α : Type*} {s t : Set (FreeGroup α)} (h : s = t) :
    PresentedGroup s ≃* PresentedGroup t := by
  subst t
  exact MulEquiv.refl _

def equiv : CFSG.Models.Presentations.McL.Model ≃* CFSG.Blueprint.NativeSporadic.McL :=
  (quotientEquiv (show {w | w ∈ CFSG.Models.Presentations.McL.relators} =
    {w | w ∈ UpstreamSporadicPresentationRows.McL.literalRelators} from rfl)).trans
      UpstreamMcLaughlinNativeEquivalence.equiv.symm

end SymmetricSubgroupAsymptotics.McLaughlinActualNativeEquivalenceLegacy
