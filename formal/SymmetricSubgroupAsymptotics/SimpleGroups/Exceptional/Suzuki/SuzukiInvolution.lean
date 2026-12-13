import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Suzuki.SuzukiInvolutionData
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.MatrixProgram
import SymmetricSubgroupAsymptotics.SimpleGroups.ElementaryMotion
import CFSG.Blueprint.NativeSporadic

/-! The relations for `SuzukiInvolutionData`, checked in the kernel with 64 x 64 matrices over the field with three elements. -/
set_option autoImplicit false
set_option maxRecDepth 100000

#matrix_program SymmetricSubgroupAsymptotics.SuzukiInvolution.Cert SymmetricSubgroupAsymptotics.SuzukiInvolution.program 313 3 64 2 3
  CFSG.Blueprint.NativeSporadic.SuzSeed1 CFSG.Blueprint.NativeSporadic.SuzSeed2

namespace SymmetricSubgroupAsymptotics.SuzukiInvolution
open CFSG.Blueprint ElementaryMotion

/-- Register `n` is the product of registers `a` and `b`. -/
abbrev IsMul (n a b : ℕ) : Prop := 3 ≤ n ∧ n < size ∧ Nat.land (Cert.P n) 1048575 = a ∧ Nat.shiftRight (Cert.P n) 20 = b
abbrev Same (m n : ℕ) : Prop := m < size ∧ n < size ∧ Nat.beq (Cert.V m) (Cert.V n) = true

theorem check_z : IsMul zzI zI zI ∧ Same zzI 2 ∧ zI < size := by decide +kernel
theorem check_e : ∀ i j, IsMul (eeI i j) (eI i) (eI j) ∧ Same (eeI i j) (eeI j i) := by decide +kernel
theorem check_ee : ∀ i, Same (eeI i i) 2 := by decide +kernel
theorem check_ez : ∀ i, IsMul (ezI i) (eI i) zI ∧ IsMul (zeI i) zI (eI i) ∧ Same (ezI i) (zeI i) := by decide +kernel
theorem check_zero : rI 0 = 2 := by decide +kernel
theorem check_r : ∀ i : Fin 5, ∀ m : Fin 32, m.val < 2 ^ i.val →
    (m = 0 ∧ rI (Fin.ofNat 32 (m.val + 2 ^ i.val)) = eI i) ∨ IsMul (rI (Fin.ofNat 32 (m.val + 2 ^ i.val))) (rI m) (eI i) := by
  decide +kernel
theorem check_f : ∀ v : Fin 32, v ≠ 0 → IsMul (rzI v) (rI v) zI ∧ IsMul (frI v) (fI v) (rI v) ∧ IsMul (rfI v) (rzI v) (fI v) ∧
    Same (frI v) (rfI v) ∧ IsMul (fzI v) (fI v) zI ∧ IsMul (zfI v) zI (fI v) ∧ Same (fzI v) (zfI v) := by decide +kernel
theorem check_ne : Cert.lay.vec (Cert.lay.unit 0) (Cert.V zI) ≠ Cert.lay.unit 0 := by decide +kernel

/-- The product of the commuting involutions `a i` with exponents `v i`. -/
theorem hom_eq {S : Type*} [Group S] (a : Fin 5 → S) (ha : ∀ i, a i * a i = 1) (hc : ∀ i j, a i * a j = a j * a i) (v : Fin 5 → Two) :
    hom a ha hc v = a 0 ^ (Multiplicative.toAdd (v 0)).val * a 1 ^ (Multiplicative.toAdd (v 1)).val *
      a 2 ^ (Multiplicative.toAdd (v 2)).val * a 3 ^ (Multiplicative.toAdd (v 3)).val * a 4 ^ (Multiplicative.toAdd (v 4)).val := by
  have h : ∀ i x, hom a ha hc (Pi.mulSingle i x) = a i ^ (Multiplicative.toAdd x).val := fun i x =>
    MonoidHom.noncommPiCoprod_mulSingle (fun i => power (a i) (ha i)) i x
  conv_lhs => rw [← Finset.univ_prod_mulSingle v, Fin.prod_univ_five, map_mul, map_mul, map_mul, map_mul, h, h, h, h, h]

theorem two_val (x : Two) : (Multiplicative.toAdd x).val = 0 ∧ x = 1 ∨ (Multiplicative.toAdd x).val = 1 := by
  rcases two_cases x with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr rfl

theorem motion {S : Type*} [Group S] (u : ℕ → S) (hmul : ∀ n a b, IsMul n a b → u n = u a * u b) (h1 : u 2 = 1)
    (heq : ∀ m n, Same m n → u m = u n) (hne : u zI ≠ 1) :
    ∃ (ι : (Fin 5 → Two) →* S) (z : S), z * z = 1 ∧ z ≠ 1 ∧ (∀ v, ι v * z = z * ι v) ∧
      ∀ v, v ≠ 1 → ∃ f, f * z = z * f ∧ f * ι v * f⁻¹ = ι v * z := by
  have hz : u zI * u zI = 1 := by rw [← hmul _ _ _ check_z.1, heq _ _ check_z.2.1, h1]
  have he : ∀ i, u (eI i) * u (eI i) = 1 := fun i => by rw [← hmul _ _ _ (check_e i i).1, heq _ _ (check_ee i), h1]
  have hc : ∀ i j, u (eI i) * u (eI j) = u (eI j) * u (eI i) := fun i j => by
    rw [← hmul _ _ _ (check_e i j).1, ← hmul _ _ _ (check_e j i).1, heq _ _ (check_e i j).2]
  have hez : ∀ i, u (eI i) * u zI = u zI * u (eI i) := fun i => by
    rw [← hmul _ _ _ (check_ez i).1, ← hmul _ _ _ (check_ez i).2.1, heq _ _ (check_ez i).2.2]
  have hr : ∀ i : Fin 5, ∀ m : Fin 32, m.val < 2 ^ i.val →
      u (rI (Fin.ofNat 32 (m.val + 2 ^ i.val))) = u (rI m) * u (eI i) := by
    intro i m hm
    rcases check_r i m hm with ⟨rfl, h⟩ | h
    · rw [h, check_zero, h1, one_mul]
    · exact hmul _ _ _ h
  have hbit : ∀ (i : Fin 5) (m b : ℕ), m < 2 ^ i.val → b = 0 ∨ b = 1 →
      u (rI (Fin.ofNat 32 (m + 2 ^ i.val * b))) = u (rI (Fin.ofNat 32 m)) * u (eI i) ^ b := by
    intro i m b hm hb
    have hi : 2 ^ i.val ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    rcases hb with rfl | rfl
    · rw [mul_zero, add_zero, pow_zero, mul_one]
    · have h2 : (Fin.ofNat 32 m).val = m := Nat.mod_eq_of_lt (by omega)
      have h3 := hr i (Fin.ofNat 32 m) (by rw [h2]; exact hm)
      rwa [h2, ← mul_one (2 ^ i.val), ← pow_one (u (eI i))] at h3
  let ι := hom (fun i => u (eI i)) he hc
  have hι : ∀ v : Fin 5 → Two, ∃ m : Fin 32, ι v = u (rI m) ∧ (m = 0 → v = 1) := by
    intro v
    have hb : ∀ i, (Multiplicative.toAdd (v i)).val = 0 ∨ (Multiplicative.toAdd (v i)).val = 1 := fun i =>
      (two_val (v i)).imp And.left id
    have hv1 : ∀ i, (Multiplicative.toAdd (v i)).val = 0 → v i = 1 := fun i h =>
      (two_val (v i)).elim And.right fun h' => absurd (h.symm.trans h') (by decide)
    have e := hom_eq (fun i => u (eI i)) he hc v
    have b0 := hb 0
    have b1 := hb 1
    have b2 := hb 2
    have b3 := hb 3
    have b4 := hb 4
    generalize hx0 : (Multiplicative.toAdd (v 0)).val = x0 at *
    generalize hx1 : (Multiplicative.toAdd (v 1)).val = x1 at *
    generalize hx2 : (Multiplicative.toAdd (v 2)).val = x2 at *
    generalize hx3 : (Multiplicative.toAdd (v 3)).val = x3 at *
    generalize hx4 : (Multiplicative.toAdd (v 4)).val = x4 at *
    have c0 := hbit 0 0 x0 (by decide) b0
    have c1 := hbit 1 (0 + 2 ^ 0 * x0) x1 (by change _ < 2; omega) b1
    have c2 := hbit 2 (0 + 2 ^ 0 * x0 + 2 ^ 1 * x1) x2 (by change _ < 4; omega) b2
    have c3 := hbit 3 (0 + 2 ^ 0 * x0 + 2 ^ 1 * x1 + 2 ^ 2 * x2) x3 (by change _ < 8; omega) b3
    have c4 := hbit 4 (0 + 2 ^ 0 * x0 + 2 ^ 1 * x1 + 2 ^ 2 * x2 + 2 ^ 3 * x3) x4 (by change _ < 16; omega) b4
    have hz0 : u (rI (Fin.ofNat 32 0)) = 1 := by change u (rI 0) = 1; rw [check_zero, h1]
    refine ⟨Fin.ofNat 32 (0 + 2 ^ 0 * x0 + 2 ^ 1 * x1 + 2 ^ 2 * x2 + 2 ^ 3 * x3 + 2 ^ 4 * x4), ?_, ?_⟩
    · refine e.trans (Eq.trans ?_ c4.symm)
      refine congrArg (· * _) (Eq.trans ?_ c3.symm)
      refine congrArg (· * _) (Eq.trans ?_ c2.symm)
      refine congrArg (· * _) (Eq.trans ?_ c1.symm)
      refine congrArg (· * _) (Eq.trans ?_ c0.symm)
      rw [hz0, one_mul]
    · intro h
      have h2 := congrArg Fin.val h
      change (0 + 2 ^ 0 * x0 + 2 ^ 1 * x1 + 2 ^ 2 * x2 + 2 ^ 3 * x3 + 2 ^ 4 * x4) % 32 = 0 at h2
      funext i
      refine hv1 i ?_
      fin_cases i
      · change (Multiplicative.toAdd (v 0)).val = 0; omega
      · change (Multiplicative.toAdd (v 1)).val = 0; omega
      · change (Multiplicative.toAdd (v 2)).val = 0; omega
      · change (Multiplicative.toAdd (v 3)).val = 0; omega
      · change (Multiplicative.toAdd (v 4)).val = 0; omega
  refine ⟨ι, u zI, hz, hne, hom_commute (fun i => u (eI i)) he hc hez, fun v hv => ?_⟩
  obtain ⟨m, hm, hm0⟩ := hι v
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := check_f m fun h => hv (hm0 h)
  refine ⟨u (fI m), ?_, ?_⟩
  · rw [← hmul _ _ _ k5, ← hmul _ _ _ k6, heq _ _ k7]
  · rw [hm, mul_inv_eq_iff_eq_mul, ← hmul _ _ _ k2, ← hmul _ _ _ k1, ← hmul _ _ _ k3, heq _ _ k4]

theorem witness : ∃ (ι : (Fin 5 → Two) →* NativeSporadic.Suz) (z : NativeSporadic.Suz), z * z = 1 ∧ z ≠ 1 ∧
    (∀ v, ι v * z = z * ι v) ∧ ∀ v, v ≠ 1 → ∃ f, f * z = z * f ∧ f * ι v * f⁻¹ = ι v * z := by
  have h := MatrixProgram.exists_units Cert.lay Cert.lay_ok (N := size) (a := 2) (b := 3) (by decide) Cert.decA Cert.decB Cert.one
    Cert.steps Cert.ordA Cert.ordB (by decide) (by decide)
  rw [← Cert.LA_eq, ← Cert.LB_eq] at h
  obtain ⟨u, h1, h2, h3, h4⟩ := h
  exact motion u (fun n a b h => (h1 n h.1 h.2.1).trans (congrArg₂ (fun x y => u x * u y) h.2.2.1 h.2.2.2)) h2
    (fun m n h => h3 m n h.1 h.2.1 (Nat.eq_of_beq_eq_true h.2.2)) (h4 zI 0 check_z.2.2 (by decide) check_ne)

end SymmetricSubgroupAsymptotics.SuzukiInvolution
