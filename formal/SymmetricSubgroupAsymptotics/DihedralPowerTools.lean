module
public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic.Group
public section
namespace SymmetricSubgroupAsymptotics.DihedralPowerTools

/-- A power of a product of involutions that is itself an involution
commutes with each endpoint. No finiteness or order recognition is used. -/
theorem commute_left {G : Type*} [Group G] (a b f : G) (n : ℕ)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hf : f = (a * b) ^ n) (hff : f ^ 2 = 1) : Commute a f := by
  have haa : a * a = 1 := by simpa only [pow_two] using ha
  have hbb : b * b = 1 := by simpa only [pow_two] using hb
  have hai : a⁻¹ = a := inv_eq_iff_mul_eq_one.mpr haa
  have hbi : b⁻¹ = b := inv_eq_iff_mul_eq_one.mpr hbb
  have hfi : f⁻¹ = f := inv_eq_iff_mul_eq_one.mpr (by simpa only [pow_two] using hff)
  have hc : MulAut.conj a (a * b) = (a * b)⁻¹ := by
    calc
      MulAut.conj a (a * b) = b * a := by
        simp [MulAut.conj_apply, hai, ← mul_assoc, haa]
      _ = (a * b)⁻¹ := by rw [mul_inv_rev, hai, hbi]
  have hcF : MulAut.conj a f = f := by
    calc
      MulAut.conj a f = MulAut.conj a ((a * b) ^ n) := congrArg _ hf
      _ = ((a * b)⁻¹) ^ n := by rw [map_pow, hc]
      _ = ((a * b) ^ n)⁻¹ := inv_pow _ _
      _ = f⁻¹ := congrArg Inv.inv hf.symm
      _ = f := hfi
  change a * f = f * a
  have h : a * f * a⁻¹ = f := by simpa only [MulAut.conj_apply] using hcF
  calc
    a * f = (a * f * a⁻¹) * a := by group
    _ = f * a := by rw [h]

end SymmetricSubgroupAsymptotics.DihedralPowerTools
