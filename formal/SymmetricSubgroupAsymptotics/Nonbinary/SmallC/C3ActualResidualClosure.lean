import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3ResidualClosure
import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3HighSemisimpleOwnerRelabel
import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryHighEarlierOwnerSoluble

/-! After both old structural owners and the new actual semisimple owner
are removed on the complete physical subgroup, the high term is empty.
The same direct and low original-complement rows therefore remain. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics

def C3ActualFinalResidualPredicate (b : ℕ)
    (H : Subgroup (ternaryRegularAction×Equiv.Perm (Fin b))) : Prop :=
  C3FinalResidualPredicate b H ∧
    ¬C3PhysicalHighSemisimpleOwner (3+b)
      (relabelSubgroup (c3ResidualPointEquiv b)
        (H.map (fusionOrbitAction ternaryRegularAction)))

theorem c3ActualFinalResidualPredicate_natural (b : ℕ) :
    FusionOrbitNatural ternaryRegularAction (C3ActualFinalResidualPredicate b) := by
  apply fusionOrbitNatural_of_relabel_invariant ternaryRegularAction
    (c3ResidualPointEquiv b)
    (fun G => (¬IsCriticalSubgroup (3+b) G ∧
      FirstOwned (ownerOrResidualEligible c3PhysicalStructuralBranchMenu (3+b))
        (Fin.last 4) G) ∧ ¬C3PhysicalHighSemisimpleOwner (3+b) G)
  intro s G
  exact and_congr
    (ordinaryRemainder_firstOwned_relabel_iff (3+b)
      (ownerOrResidualEligible c3PhysicalStructuralBranchMenu (3+b))
      (fun i t K => ownerOrResidualEligible_natural c3PhysicalStructuralBranchMenu
        c3PhysicalStructuralBranchMenu_natural rfl t i K) (Fin.last 4) s G)
    (not_congr (c3PhysicalHighSemisimpleOwner_relabel_iff rfl s G))

end SymmetricSubgroupAsymptotics
