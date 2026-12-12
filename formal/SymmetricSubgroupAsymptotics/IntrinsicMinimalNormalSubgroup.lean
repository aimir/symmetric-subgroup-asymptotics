module

public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics

/-- A nontrivial minimal normal subgroup. -/
def IsMinimalNormalSubgroup {G : Type} [Group G]
    (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧
    ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → M ≤ N → M = N

end SymmetricSubgroupAsymptotics
