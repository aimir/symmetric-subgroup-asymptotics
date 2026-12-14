module

public import CFSG.LocalAnalysis.ComponentInitial.FieldFiniteAutomorphism

public noncomputable section
namespace CFSG.TauCetiBridge.EvenFiniteFieldNarrowE
open CFSG.LocalAnalysis.ComponentInitial
private theorem power_apply {K : Type} [Field K] {p : ℕ} {φ : K ≃+* K}
    (hφ : ∀ c, φ c = c ^ p) (n : ℕ) (c : K) : (φ ^ n) c = c ^ (p ^ n) := by
  induction n with
  | zero => rw [pow_zero, RingAut.one_apply, pow_zero, pow_one]
  | succ n ih => rw [pow_succ', RingAut.mul_apply, ih, hφ, ← pow_mul, ← pow_succ]

theorem exists_pow_two_pow_apply {f : ℕ} (hf : 1 ≤ f) {K : Type} [Field K]
    (hK : Nat.card K = 2 ^ f) (δ : K ≃+* K) : ∃ j : ℕ, ∀ c, δ c = c ^ 2 ^ j := by
  obtain ⟨fr, hfr, hord, hzp, -⟩ := finite_field_automorphism_fixed_field_cardinality
    Nat.prime_two hf hK
  have hδ : δ ∈ Subgroup.zpowers fr := by rw [hzp]; exact Subgroup.mem_top δ
  have hfin : IsOfFinOrder fr := orderOf_pos_iff.mp (by rw [hord]; omega)
  obtain ⟨j, hj⟩ := (hfin.mem_powers_iff_mem_zpowers).mpr hδ
  exact ⟨j, fun c => by rw [← hj, power_apply hfr j]⟩
end CFSG.TauCetiBridge.EvenFiniteFieldNarrowE
