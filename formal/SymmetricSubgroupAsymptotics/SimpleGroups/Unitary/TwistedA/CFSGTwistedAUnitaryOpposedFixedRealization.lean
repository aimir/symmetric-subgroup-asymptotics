module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.CFSGTwistedAUnitaryMixedNormalization
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.Hermitian.CFSGHermitianFixedProjectionRemainder
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.Hermitian.CFSGHermitianOrthogonalSum
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.Hermitian.CFSGHermitianCorrectionRange
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.CFSGTwistedAUnitaryRankTwoSingularSpan
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.CFSGFiniteHermitianPerpLattice
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.Hermitian.CFSGHermitianAnisotropicBypass
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.Hermitian.CFSGHermitianMiddleEdgeIndependence
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.Hermitian.CFSGHermitianLocalPairPiece
public import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGLinearMiddleRayComparison
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.Hermitian.CFSGHermitianOrthogonalCrossSum
public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.Hermitian.CFSGHermitianThreeRayPencilFixation

@[expose] public section

/-! A literal rank3/4 point permutation fixing its original opposed
planes is realized by a CONSTRUCTED linear similitude. The common mixed
ratio and the odd middle coefficient are both derived, not supplied. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGTwistedAUnitaryCoordinates
open CFSGTwistedANaturalMatrices CFSGSerreOrdinaryTwists CFSGHermitianOrthogonalSpan
open CFSGHermitianSimilitudeGroup

abbrev UnitaryLinearPointPieces (q : CFSG.PrimePower) (r : ℕ) (f : Equiv.Perm (UnitaryPoint q r)) : Prop :=
  ∀ M : MaximalSpace (definingFieldAutomorphism q 2)
    (signedReversalUnit (q.Extension 2) r : Mat (q.Extension 2) r),
    Nonempty (SemilinearPiece (definingFieldAutomorphism q 2)
      (signedReversalUnit (q.Extension 2) r : Mat (q.Extension 2) r) f
      ⟨M.val,M.property.1⟩ (RingEquiv.refl (q.Extension 2)))

private theorem postcompose_cancel (q : CFSG.PrimePower) (r : ℕ)
    (g : similitudes (definingFieldAutomorphism q 2) (signedReversalUnit (q.Extension 2) r))
    (f : Equiv.Perm (UnitaryPoint q r)) (R : UnitaryPoint q r) :
    singularPointHom (definingFieldAutomorphism q 2) (signedReversalUnit (q.Extension 2) r) g
      (unitarySimilitudePostcompose q r g f R) = f R := by
  change (singularPointHom (definingFieldAutomorphism q 2) (signedReversalUnit (q.Extension 2) r) g)
    ((singularPointHom (definingFieldAutomorphism q 2) (signedReversalUnit (q.Extension 2) r) g⁻¹) (f R)) = f R
  rw [map_inv]
  exact (singularPointHom (definingFieldAutomorphism q 2) (signedReversalUnit (q.Extension 2) r) g).apply_symm_apply (f R)

end SymmetricSubgroupAsymptotics.CFSGTwistedAUnitaryCoordinates
