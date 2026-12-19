module

public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3PhysicalOwnerBranches
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3PhysicalFrontier

@[expose] public section

/-!
# Closing the residual regular-C3 physical branch

The complete physical high-C3 owner is placed first in a singleton owner
menu and followed by the canonical residual branch.  On that residual
predicate the high trivial-axis family is empty.  The complete regular-C3
family therefore consists only of the already checked direct and low rows.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics

/-- The fixed complete physical labels used by the residual C3 row. -/
def c3ResidualPointEquiv (b : ℕ) :
    TernaryCyclic ⊕ Fin b ≃ Fin (3+b) :=
  (Equiv.sumCongr RepeatedMarkerOwnerBound.ternaryFinEquiv
    (Equiv.refl _)).trans finSumFinEquiv

/-- The exact noncritical residual predicate after the high-C3 structural
owner.  It is tested on the reconstructed complete physical subgroup. -/
def C3FinalResidualPredicate (b : ℕ)
    (H : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b))) : Prop :=
  ¬ IsCriticalSubgroup (3+b)
      (relabelSubgroup (c3ResidualPointEquiv b)
        (H.map (fusionOrbitAction ternaryRegularAction))) ∧
    FirstOwned
      (ownerOrResidualEligible c3PhysicalStructuralBranchMenu (3+b))
      (Fin.last 4)
      (relabelSubgroup (c3ResidualPointEquiv b)
        (H.map (fusionOrbitAction ternaryRegularAction)))

theorem c3FinalResidualPredicate_natural (b : ℕ) :
    FusionOrbitNatural ternaryRegularAction
      (C3FinalResidualPredicate b) := by
  apply fusionOrbitNatural_of_relabel_invariant ternaryRegularAction
    (c3ResidualPointEquiv b)
    (fun G => ¬ IsCriticalSubgroup (3+b) G ∧
      FirstOwned
        (ownerOrResidualEligible c3PhysicalStructuralBranchMenu (3+b))
        (Fin.last 4) G)
  intro s G
  exact ordinaryRemainder_firstOwned_relabel_iff (3+b)
    (ownerOrResidualEligible c3PhysicalStructuralBranchMenu (3+b))
    (fun i t K => ownerOrResidualEligible_natural
      c3PhysicalStructuralBranchMenu
      c3PhysicalStructuralBranchMenu_natural rfl t i K)
    (Fin.last 4) s G

end SymmetricSubgroupAsymptotics

end
