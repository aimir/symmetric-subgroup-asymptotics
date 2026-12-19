module

public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3PhysicalOwnerFirstFusion

@[expose] public section

/-!
# Finite widths for the high-C3 first-owner cover

The general non-2 action index is allowed to have arbitrary width.  In the
first c=1 application the retained strict high pair and the four named
ternary inputs force the deleted owner orbit to one of six literal widths.
This file records that finite reduction on the same witness used by the
first-owner fusion chart.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics

inductive C3HighWidthLabel
  | three | four | six | nine | twelve | twentySeven
  deriving DecidableEq, Fintype

def C3HighWidthLabel.width : C3HighWidthLabel → ℕ
  | .three => 3
  | .four => 4
  | .six => 6
  | .nine => 9
  | .twelve => 12
  | .twentySeven => 27

theorem C3HighWidthLabel.width_pos (d : C3HighWidthLabel) : 0 < d.width := by
  cases d <;> decide

theorem C3HighWidthLabel.exists_of_degree_menu {w : ℕ}
    (h : w = 3 ∨ w = 4 ∨ w = 6 ∨ w = 9 ∨ w = 12 ∨ w = 27) :
    ∃ d : C3HighWidthLabel, d.width = w := by
  rcases h with h3 | h4 | h6 | h9 | h12 | h27
  · exact ⟨.three, h3.symm⟩
  · exact ⟨.four, h4.symm⟩
  · exact ⟨.six, h6.symm⟩
  · exact ⟨.nine, h9.symm⟩
  · exact ⟨.twelve, h12.symm⟩
  · exact ⟨.twentySeven, h27.symm⟩

abbrev C3HighActionIndex :=
  Σ d : C3HighWidthLabel, Non2TransitiveActionClass (Fin d.width)

def c3HighAction (j : C3HighActionIndex) :
    Subgroup (Equiv.Perm (Fin j.1.width)) :=
  j.2.representative

end SymmetricSubgroupAsymptotics

end
