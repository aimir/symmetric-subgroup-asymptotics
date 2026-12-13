module

public import SymmetricSubgroupAsymptotics.GroupTheory.IntegerLogSquareRootCeilingCertificate
public import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.TraceyCoarseCeilingMonotonicity

@[expose] public section

/-! An explicit scalar certificate, independent of any group classifier. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SymmetricSubgroupAsymptotics.PolynomialRankExponentialDegreeCeiling

theorem polynomial_le_six_pow (k : ℕ) (hk : 2 ≤ k) :
    k^2+k+16 ≤ 6^k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => norm_num
  | succ j ih =>
    have ih' := ih (by omega)
    rw [show 2 + (j+1) = (2+j)+1 by omega, pow_succ 6 (2+j)]
    nlinarith only [ih']

theorem five_mul_le_sixteen_pow (k : ℕ) : 5*k ≤ 16^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have hp : 1 ≤ 16^k := Nat.one_le_pow _ _ (by decide)
    nlinarith only [ih, hp]

theorem rank_le_ceiling (k n d : ℕ) (hk : 2 ≤ k)
    (hn : 28^k ≤ n) (hd : d ≤ 16+k+k^2) :
    d ≤ traceyPermutationGeneratorCeiling n := by
  have hk0 : 0 < k := by omega
  have hK : 16+k+k^2 ≤ 6^k := by
    simpa only [add_comm, add_left_comm, add_assoc] using! polynomial_le_six_pow k hk
  have hpow : (28^k)^1 ≤ 2^(5*k) := by
    rw [pow_one, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 28 ≤ 2^5) k
  have hsq : ((16+k+k^2)-1)^2*(5*k) < (28^k)^2 := by
    calc
      _ ≤ (6^k)^2*16^k := Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.sub_le _ _ |>.trans hK) 2)
        (five_mul_le_sixteen_pow k)
      _ = 576^k := by rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
      _ < 784^k := pow_lt_pow_left₀ (by decide : (576 : ℕ) < 784) (by omega) hk0.ne'
      _ = (28^k)^2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hn2 : 2 ≤ 28^k := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 28) (show 1 ≤ k by omega)
    norm_num only [pow_one] at hh
    omega
  have hc := IntegerLogSquareRootCeilingCertificate.le_ceil_of_square
    (28^k) 1 (5*k) (16+k+k^2) hn2 (by decide) (by omega) hpow (by simpa using! hsq)
  exact hd.trans (hc.trans (TraceyCoarseCeilingMonotonicity.ceiling_mono hn2 hn))

end SymmetricSubgroupAsymptotics.PolynomialRankExponentialDegreeCeiling
