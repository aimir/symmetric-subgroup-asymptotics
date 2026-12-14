import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HigmanSims.UpstreamHigmanSimsNativeEquivalence
import SymmetricSubgroupAsymptotics.External.CFSG.Models.Presentations.HS

/-! Legacy side of the exact original-presentation/actual-native transport.
No simplicity, finite-order, recognition or surjectivity premise is supplied. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HigmanSimsActualNativeEquivalenceLegacy

private def quotientEquiv {α : Type*} {s t : Set (FreeGroup α)} (h : s = t) :
    PresentedGroup s ≃* PresentedGroup t := by
  subst t
  exact MulEquiv.refl _

def equiv : CFSG.Models.Presentations.HS.Model ≃* CFSG.Blueprint.NativeSporadic.HS :=
  (quotientEquiv (show {w | w ∈ CFSG.Models.Presentations.HS.relators} =
    {w | w ∈ UpstreamSporadicPresentationRows.HS.literalRelators} from rfl)).trans
      UpstreamHigmanSimsNativeEquivalence.equiv.symm

end SymmetricSubgroupAsymptotics.HigmanSimsActualNativeEquivalenceLegacy
