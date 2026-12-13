import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SolvableCardEighteen

/-- Elementary order18 solvability: a Sylow3 subgroup has index2, hence
is normal; it and the order2 quotient are prime-power groups. -/
theorem solvable {G : Type*} [Group G] [Finite G] (hcard : Nat.card G=18) :
    Group.IsSolvable G := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := default
  let S : Subgroup G := P
  have hP : Nat.card S=9 := by
    change Nat.card P=9
    rw [Sylow.card_eq_multiplicity,hcard]
    have hf : (18 : ℕ).factorization 3=2 := by
      rw [show (18 : ℕ)=2*3^2 by decide,
        Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_three,Nat.prime_two.factorization]
      norm_num
    rw [hf]
    norm_num
  have hindex : S.index=2 := by
    have h := S.card_mul_index
    rw [hP,hcard] at h
    omega
  letI : S.Normal := S.normal_of_index_eq_two hindex
  letI : Group.IsNilpotent S := P.isPGroup'.isNilpotent
  letI : Group.IsSolvable S := inferInstance
  have hquot : Nat.card (G ⧸ S)=2 := by rw [←Subgroup.index_eq_card,hindex]
  have hq : IsPGroup 2 (G ⧸ S) := IsPGroup.of_card (n:=1) (by simpa using hquot)
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Group.IsNilpotent (G ⧸ S) := hq.isNilpotent
  letI : Group.IsSolvable (G ⧸ S) := inferInstance
  exact Group.isSolvable_of_subgroup_quotient S
end SymmetricSubgroupAsymptotics.SolvableCardEighteen
