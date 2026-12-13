import SymmetricSubgroupAsymptotics.SimpleGroups.InvolutionMotion
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Data.ZMod.Basic

/-! `InvolutionMotion` for an elementary abelian 2-group with generators `e i`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.ElementaryMotion
open MulAction

abbrev Two := Multiplicative (ZMod 2)

variable {S : Type*} [Group S]

/-- The homomorphism from the group of order two given by an element `a` with `a * a = 1`. -/
def power (a : S) (ha : a * a = 1) : Two →* S where
  toFun x := a ^ (Multiplicative.toAdd x).val
  map_one' := by rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' x y := by
    rw [toAdd_mul]
    generalize Multiplicative.toAdd x = i
    generalize Multiplicative.toAdd y = j
    fin_cases i <;> fin_cases j
    · change a ^ 0 = a ^ 0 * a ^ 0; simp
    · change a ^ 1 = a ^ 0 * a ^ 1; simp
    · change a ^ 1 = a ^ 1 * a ^ 0; simp
    · change a ^ 0 = a ^ 1 * a ^ 1; simp [ha]

theorem power_commute {a b : S} (ha : a * a = 1) (hb : b * b = 1) (h : a * b = b * a) (x y : Two) :
    Commute (power a ha x) (power b hb y) := (Commute.pow_pow h _ _ : _)

theorem two_cases (x : Two) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  change (Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1)
  generalize Multiplicative.toAdd x = i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem power_gen (a : S) (ha : a * a = 1) : power a ha (Multiplicative.ofAdd 1) = a := by
  change a ^ (1 : ZMod 2).val = a
  rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]

section Hom
variable {n : ℕ} (e : Fin n → S) (he : ∀ i, e i * e i = 1) (hc : ∀ i j, e i * e j = e j * e i)

def hom : (Fin n → Two) →* S := MonoidHom.noncommPiCoprod (fun i => power (e i) (he i)) fun i j _ =>
  power_commute (he i) (he j) (hc i j)

theorem hom_single (i : Fin n) : hom e he hc (Pi.mulSingle i (Multiplicative.ofAdd 1)) = e i := by
  exact (MonoidHom.noncommPiCoprod_mulSingle (fun i => power (e i) (he i)) i _).trans (power_gen _ _)

omit he hc in
theorem ext_two {φ ψ : (Fin n → Two) →* S}
    (h : ∀ i, φ (Pi.mulSingle i (Multiplicative.ofAdd 1)) = ψ (Pi.mulSingle i (Multiplicative.ofAdd 1))) : φ = ψ := by
  have h1 := (MonoidHom.noncommPiCoprodEquiv (N := fun _ : Fin n => Two) (M := S)).symm.injective (a₁ := φ) (a₂ := ψ)
  apply h1
  refine Subtype.ext (funext fun i => MonoidHom.ext fun x => ?_)
  change φ (Pi.mulSingle i x) = ψ (Pi.mulSingle i x)
  rcases two_cases x with rfl | rfl
  · rw [Pi.mulSingle_one, map_one, map_one]
  · exact h i

theorem hom_commute {z : S} (hz : ∀ i, e i * z = z * e i) (v : Fin n → Two) : hom e he hc v * z = z * hom e he hc v := by
  have h : (MulAut.conj z).toMonoidHom.comp (hom e he hc) = hom e he hc := ext_two fun i => by
    change z * hom e he hc _ * z⁻¹ = _
    rw [hom_single, ← hz i, mul_inv_cancel_right]
  have h1 := DFunLike.congr_fun h v
  change z * hom e he hc v * z⁻¹ = hom e he hc v at h1
  rw [mul_inv_eq_iff_eq_mul] at h1
  exact h1.symm

/-- An element `f` that multiplies each generator by `1` or `z` multiplies `v` by `z` or `1`, according to the number of
generators in `v` that `f` does not fix. -/
theorem conj_hom {z f : S} (hz2 : z * z = 1) (hz : ∀ i, e i * z = z * e i) (c : Fin n → ZMod 2)
    (hf : ∀ i, f * e i * f⁻¹ = e i * z ^ (c i).val) (v : Fin n → Two) :
    f * hom e he hc v * f⁻¹ = hom e he hc v * z ^ (∑ i, Multiplicative.toAdd (v i) * c i : ZMod 2).val := by
  let χ : (Fin n → Two) →* Two :=
    { toFun := fun v => Multiplicative.ofAdd (∑ i, Multiplicative.toAdd (v i) * c i)
      map_one' := by simp
      map_mul' := fun v w => by
        rw [← ofAdd_add, ← Finset.sum_add_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Pi.mul_apply, toAdd_mul, add_mul]) }
  have hcomm : ∀ (v : Fin n → Two) (x : Two), Commute (hom e he hc v) (power z hz2 x) := fun v x =>
    Commute.pow_right (hom_commute e he hc hz v) _
  let ψ : (Fin n → Two) →* S := (MonoidHom.noncommCoprod (hom e he hc) (power z hz2) hcomm).comp ((MonoidHom.id _).prod χ)
  have hψ : ∀ v, ψ v = hom e he hc v * power z hz2 (χ v) := fun _ => rfl
  have h : (MulAut.conj f).toMonoidHom.comp (hom e he hc) = ψ := ext_two fun i => by
    rw [hψ]
    change f * hom e he hc _ * f⁻¹ = _
    rw [hom_single, hf]
    congr 1
    change z ^ _ = z ^ (∑ j, Multiplicative.toAdd ((Pi.mulSingle i (Multiplicative.ofAdd 1) : Fin n → Two) j) * c j : ZMod 2).val
    rw [Finset.sum_eq_single i]
    · rw [Pi.mulSingle_eq_same, toAdd_ofAdd, one_mul]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, toAdd_one, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact DFunLike.congr_fun h v

end Hom

/-- Commuting involutions `e i` and elements `f j` that multiply them by powers of `z`, such that for every nonzero `v` some `f j`
multiplies `v` by `z`. -/
theorem le_card_moved {n m : ℕ} {X : Type*} [MulAction S X] [Finite X] {z : S} (hz2 : z * z = 1) (e : Fin n → S)
    (he : ∀ i, e i * e i = 1) (hc : ∀ i j, e i * e j = e j * e i) (hz : ∀ i, e i * z = z * e i) (f : Fin m → S)
    (hfz : ∀ j, f j * z = z * f j) (c : Fin m → Fin n → ZMod 2) (hf : ∀ j i, f j * e i * (f j)⁻¹ = e i * z ^ (c j i).val)
    (hnd : ∀ v : Fin n → ZMod 2, v ≠ 0 → ∃ j, ∑ i, v i * c j i = 1) {x : X} (hx : z • x ≠ x) :
    2 * 2 ^ n ≤ Nat.card {y : X // z • y ≠ y} := by
  have hcard : Nat.card (Fin n → Two) = 2 ^ n := by
    rw [Nat.card_fun, Nat.card_fin, show Nat.card Two = 2 from Nat.card_zmod 2]
  rw [← hcard]
  refine InvolutionMotion.le_card_moved (hom e he hc) (fun v hv => ?_) (hom_commute e he hc hz) hz2 hx
  obtain ⟨j, hj⟩ := hnd (fun i => Multiplicative.toAdd (v i)) fun h => hv (funext fun i => congrFun h i)
  refine ⟨f j, hfz j, ?_⟩
  rw [conj_hom e he hc hz2 hz (c j) (hf j), hj, show (1 : ZMod 2).val = 1 from rfl, pow_one]

end SymmetricSubgroupAsymptotics.ElementaryMotion
