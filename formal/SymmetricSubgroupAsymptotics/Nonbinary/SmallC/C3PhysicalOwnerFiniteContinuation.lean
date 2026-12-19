module

public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3PhysicalOwnerFiniteFusion
public import SymmetricSubgroupAsymptotics.GroupTheory.ForwardEstimateAlgebra
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C1DegreeNineSourcePatternRelabel

@[expose] public section

/-!
# Finite continuation for the high-C3 physical owners

This is the numerical attachment point for the first c=1 audit.  The six
possible retained widths, their actual non-2 action classes, and the four
first-owner branches form one finite index.  Any exponentially decaying
bound for each resulting canonical physical family therefore gives a single
complete forward estimate for the high-C3 owner sector.

The sector is the split c=1 owner of the manuscript: the complete physical
subgroup has exactly one regular `C3` orbit and no natural `A4` orbit.  This
source pattern is carried by every cell predicate as a conjunct of the
first-owner menu.  The unrestricted branch menu, and therefore the final
residual row, are unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

/-- The high-C3 branch menu evaluated only on complete physical subgroups
with the exact c=1 source pattern. -/
def c3PatternStructuralBranchMenu
    (n : ℕ) (i : Fin 4) (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  c3PhysicalStructuralBranchMenu n i G ∧ C1DegreeNineSourcePattern G

theorem c3PatternStructuralBranchMenu_natural :
    DegreeNaturalOwnerMenu c3PatternStructuralBranchMenu := by
  intro m n hmn e i G
  exact and_congr (c3PhysicalStructuralBranchMenu_natural hmn e i G)
    (c1DegreeNineSourcePattern_relabel_iff e G)

/-- The pattern does not depend on the branch, so it commutes with first
ownership. -/
theorem firstOwned_c3PatternStructuralBranchMenu_iff
    {n : ℕ} (i : Fin 4) (G : Subgroup (Equiv.Perm (Fin n))) :
    FirstOwned (c3PatternStructuralBranchMenu n) i G ↔
      FirstOwned (c3PhysicalStructuralBranchMenu n) i G ∧
        C1DegreeNineSourcePattern G := by
  constructor
  · rintro ⟨⟨hi, hpattern⟩, hprev⟩
    exact ⟨⟨hi, fun j hj hp => hprev j hj ⟨hp, hpattern⟩⟩, hpattern⟩
  · rintro ⟨⟨hi, hprev⟩, hpattern⟩
    exact ⟨⟨hi, hpattern⟩, fun j hj hp => hprev j hj hp.1⟩

abbrev C3HighFirstOwnerIndex :=
  Σ d : C3HighWidthLabel,
    Fin 4 × Non2TransitiveActionClass (Fin d.width)

def c3HighFirstOwnerWidth (j : C3HighFirstOwnerIndex) : ℕ :=
  j.1.width

def c3HighFirstOwnerAction (j : C3HighFirstOwnerIndex) :
    Subgroup (Equiv.Perm (Fin (c3HighFirstOwnerWidth j))) :=
  j.2.2.representative

def c3HighFirstOwnerPredicate (j : C3HighFirstOwnerIndex) (b : ℕ) :
    Subgroup (c3HighFirstOwnerAction j × Equiv.Perm (Fin b)) → Prop :=
  non2FirstOwnerPredicate c3PatternStructuralBranchMenu
    (c3HighFirstOwnerWidth j) (j.2.1, j.2.2) b

theorem c3HighFirstOwnerWidth_pos (j : C3HighFirstOwnerIndex) :
    0 < c3HighFirstOwnerWidth j :=
  C3HighWidthLabel.width_pos j.1

theorem c3HighFirstOwnerWidth_le_of_twentySeven_le
    (n : ℕ) (hn : 27 ≤ n) (j : C3HighFirstOwnerIndex) :
    c3HighFirstOwnerWidth j ≤ n := by
  rcases j with ⟨d, owner, i⟩
  cases d <;> simp only [c3HighFirstOwnerWidth, C3HighWidthLabel.width] <;> omega

theorem c3HighFirstOwnerPredicate_natural
    (j : C3HighFirstOwnerIndex) (b : ℕ) :
    FusionOrbitNatural (c3HighFirstOwnerAction j)
      (c3HighFirstOwnerPredicate j b) := by
  apply non2FirstOwnerPredicate_natural
  intro n owner e G
  exact c3PatternStructuralBranchMenu_natural rfl e owner G

/-- Complete noncritical physical subgroups accepted by the high-C3 owner,
with the exact one-regular-`C3`, no-natural-`A4` c=1 source pattern. -/
def C3PhysicalStructuralOwnerSet (n : ℕ) :
    Set (Subgroup (Equiv.Perm (Fin n))) :=
  {G | ¬ IsCriticalSubgroup n G ∧ C3PhysicalStructuralOwner n G ∧
    C1DegreeNineSourcePattern G}

def c3PhysicalStructuralOwnerRatio (n : ℕ) : ℝ :=
  (Nat.card (C3PhysicalStructuralOwnerSet n) : ℝ) / exactBenchmark n

end SymmetricSubgroupAsymptotics

end
