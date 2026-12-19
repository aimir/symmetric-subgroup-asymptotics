module

public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3PhysicalOwnerAlignedContinuation
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3C1PatternAlignedCoverage
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C1DegreeNineSourcePatternRelabel

@[expose] public section

/-!
# The aligned high-C3 continuation without the degree-three ternary cell

A width-three aligned cell whose first owner is the ternary p-group branch
is an indexing artefact.  The physical cover never needs it: on the actual
selected nested carrier, full projection onto the displayed regular `C3`
makes that triple an orbit, and the retained one-`C3` pattern forbids a
second width-three ternary orbit.  The exclusion is derived there, before
the carrier is forgotten into an enlarged canonical cell; it is not a claim
that the enlarged width-three cell is empty.

The refined index keeps every other aligned cell, and the cover and the
forward-estimate assembly are rebuilt on it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

/-- The removed indexing artefact: a width-three aligned cell whose first
owner is the ternary p-group branch. -/
def C3HighAlignedDegreeThreeTernary (j : C3HighAlignedFirstOwnerIndex) : Prop :=
  c3HighAlignedFirstOwnerWidth j = 3 ∧
    c3PhysicalOwnerKindEquiv j.1.2.1 = C3PhysicalOwnerKind.ternaryPGroup

/-- The aligned index with the width-three ternary p-group cells removed. -/
abbrev C3HighRefinedAlignedIndex :=
  {j : C3HighAlignedFirstOwnerIndex // ¬ C3HighAlignedDegreeThreeTernary j}

/-- The width of a refined aligned cell. -/
def c3HighRefinedWidth (j : C3HighRefinedAlignedIndex) : ℕ :=
  c3HighAlignedFirstOwnerWidth j.1

theorem c3HighRefinedWidth_pos (j : C3HighRefinedAlignedIndex) :
    0 < c3HighRefinedWidth j :=
  c3HighAlignedFirstOwnerWidth_pos j.1

end SymmetricSubgroupAsymptotics

end
