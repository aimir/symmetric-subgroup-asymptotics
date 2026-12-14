module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationRelationsClosed
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONPresentationRecoveriesClosed
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ONan.ONConcreteLowerBound
public import Certificates.Kernel.Bounds.ONBridge
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.ONan
public section
namespace SymmetricSubgroupAsymptotics.ONPresentationNativeFixed
open CFSG.Sporadic.ON CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.ONGPL.Native
open ONPresentationWordAlgebra ONPresentationValidity ONSchreierBasisPresentation
open ONPresentationRelationsClosed ONPresentationRecoveriesClosed

theorem surjective : Function.Surjective (toJ image relators) :=
  surjective_of_recovery image relators
    (((surjWords ())[0]!).map signedPair) (((surjWords ())[1]!).map signedPair)
    (recovery_bounded ⟨0, by decide⟩) (recovery_bounded ⟨1, by decide⟩)
    recoveryA recoveryB

-- An actual isomorphism obtained from this precise presentation homomorphism.
-- The lower and upper cardinal bounds are not themselves an identification.
theorem nonempty_mulEquiv :
    Nonempty (CFSG.Blueprint.NativeSporadic.ON ≃* TauCeti.SporadicName.ONan.Group) := by
  have hb := CertificateChecks.KernelBounds.onan
  change Finite TauCeti.SporadicName.ONan.presentation.Group ∧
    Nat.card TauCeti.SporadicName.ONan.presentation.Group ≤ 460815505920 at hb
  rw [fixed_presentation] at hb
  letI : Finite fixedPresentation.Group := hb.1
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.nonempty_mulEquiv_of_surjective
    (toJ image relators) surjective hb.2 ONConcreteLowerBound.card_J_lower
  show Nonempty (CFSG.Blueprint.NativeSporadic.ON ≃* TauCeti.SporadicName.ONan.presentation.Group)
  rw [fixed_presentation]
  exact ⟨onEquivJ.trans e⟩

end SymmetricSubgroupAsymptotics.ONPresentationNativeFixed
end
