import CFSG.RankThree.PartTwo.Census.Carrier.SpinDPoints

/-! Sparse natural coordinates of the actual upstream Spin root-unit action.
This is an algebraic matrix identity, not a carrier-recognition premise. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDSpinRootCoordinates
open CFSG.RankThree.PartTwo.Census.Carrier.SpinD
open CFSG.RankThree.PartTwo.Census.Carrier.SpinFrame
variable (n : ℕ) (K : Type) [Field K]

def flip : DI n → DI n
  | .inl i => .inr i
  | .inr i => .inl i

private theorem bmD_entry (x z : DI n) :
    ((bmD n x z : ℤ) : K) = if z = flip n x then 1 else 0 := by
  rcases x with i | i <;> rcases z with j | j
  · have hs : (Sum.inl j : DI n) ≠ flip n (Sum.inl i) := by
      intro he
      change (Sum.inl j : DI n) = Sum.inr i at he
      exact Sum.inl_ne_inr he
    rw [bmD_inl_inl, Int.cast_zero, ite_eq_right hs]
  · rw [bmD_inl_inr]
    by_cases h : i = j
    · subst j
      have hs : (Sum.inr i : DI n) = flip n (Sum.inl i) := rfl
      rw [ite_eq_left rfl, ite_eq_left hs]
      exact Int.cast_one
    · have hs : (Sum.inr j : DI n) ≠ flip n (Sum.inl i) := by
        intro he
        change (Sum.inr j : DI n) = Sum.inr i at he
        exact h (Sum.inr.inj he).symm
      rw [ite_eq_right h, ite_eq_right hs]
      exact Int.cast_zero
  · rw [bmD_inr_inl]
    by_cases h : i = j
    · subst j
      have hs : (Sum.inl i : DI n) = flip n (Sum.inr i) := rfl
      rw [ite_eq_left rfl, ite_eq_left hs]
      exact Int.cast_one
    · have hs : (Sum.inl j : DI n) ≠ flip n (Sum.inr i) := by
        intro he
        change (Sum.inl j : DI n) = Sum.inl i at he
        exact h (Sum.inl.inj he).symm
      rw [ite_eq_right h, ite_eq_right hs]
      exact Int.cast_zero
  · have hs : (Sum.inr j : DI n) ≠ flip n (Sum.inr i) := by
      intro he
      change (Sum.inr j : DI n) = Sum.inl i at he
      exact Sum.inr_ne_inl he
    rw [bmD_inr_inr, Int.cast_zero, ite_eq_right hs]

private theorem single_entry (a c b z : DI n) :
    Matrix.single a c (1 : K) b z =
      (if b = a then 1 else 0) * (if z = c then 1 else 0) := by
  by_cases hb : b = a
  · subst b
    by_cases hz : z = c
    · subst z
      simp only [Matrix.single_apply, and_self, ite_true, one_mul]
    · simp only [Matrix.single_apply, true_and, hz, Ne.symm hz,
        ite_true, ite_false, one_mul]
  · by_cases hz : z = c
    · subst z
      simp only [Matrix.single_apply, and_true, hb, Ne.symm hb,
        ite_true, ite_false, zero_mul]
    · simp only [Matrix.single_apply, hb, Ne.symm hb, hz, Ne.symm hz, false_and,
        ite_false, zero_mul]

theorem rootUnit_sparse (x y : DI n) (hxy : bmD n x y = 0)
    (hq : qdD n x * qdD n y = 0) (t : K) :
    (frame n).rho K ((frame n).rootUnit K hxy hq t) =
      1 + t • (Matrix.single x (flip n y) 1 - Matrix.single y (flip n x) 1) := by
  ext b z
  rw [CFSG.RankThree.PartTwo.Census.Carrier.SpinFrame.Frame.rho_rootUnit]
  simp only [qdD_apply, Int.cast_zero, mul_zero, zero_mul, add_zero, sub_zero,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul, bmD_entry, single_entry]
  ring

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDSpinRootCoordinates
