import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import CFSG.FeitThompson.OddOrderTheorem

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SylowTwoNormalizerSoluble

/-- Every finite-group Sylow2 normalizer is soluble: its Sylow2 is normal
and its quotient has odd order, so genuine Feit--Thompson applies. -/
theorem soluble {G : Type*} [Group G] [Finite G] (P : Sylow 2 G) :
    Group.IsSolvable (Subgroup.normalizer (P : Set G)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := Subgroup.normalizer (P : Set G)
  let Q : Sylow 2 N := P.subtype Subgroup.le_normalizer
  let T : Subgroup N := Q
  letI : T.Normal := by
    change ((P : Subgroup G).subgroupOf N).Normal
    exact (P : Subgroup G).normal_in_normalizer
  letI : Group.IsNilpotent T := Q.isPGroup'.isNilpotent
  letI : Group.IsSolvable T := inferInstance
  have hodd : Odd (Nat.card (N ⧸ T)) := by
    rw [← Subgroup.index_eq_card]
    apply Nat.not_even_iff_odd.mp
    intro heven
    exact Q.not_dvd_index heven.two_dvd
  letI : Group.IsSolvable (N ⧸ T) :=
    CFSG.FeitThompson.isSolvable_of_odd_natCard (N ⧸ T) hodd
  exact Group.isSolvable_of_subgroup_quotient T

end SymmetricSubgroupAsymptotics.SylowTwoNormalizerSoluble
