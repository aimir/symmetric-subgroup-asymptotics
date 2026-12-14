import CFSG.ClassicalGroups.Orthogonal.Matrix
import CFSG.ClassicalGroups.Orthogonal.Eichler
import CFSG.LieType.Universal.Spin.Forms
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBElementaryGroup
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual odd-B basis comparison. The old hyperbolic coordinates BOTH
scale by two, and the sum type is reassociated. Thus the actual upstream
quadratic form pulls back to 4*sum(x_i*y_i)+z^2. The four simple-root
identities below retain the upstream Eichler sign convention. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.TauCetiOddBElementaryCoordinates
open CFSGOrthogonalBSerreMatrices
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
variable (K : Type) [Field K] (r : ℕ) (h2 : (2 : K) ≠ 0)

abbrev NewIndex := Fin r ⊕ Fin r ⊕ Unit

def forward (v : Index r → K) : NewIndex r → K
  | .inl i => 2 * v (pos r i)
  | .inr (.inl i) => 2 * v (neg r i)
  | .inr (.inr _) => v (middle r)

def backward (v : NewIndex r → K) : Index r → K
  | .inl (.inl i) => (2 : K)⁻¹ * v (.inl i)
  | .inl (.inr i) => (2 : K)⁻¹ * v (.inr (.inl i))
  | .inr _ => v (.inr (.inr ()))

def basis : (Index r → K) ≃ₗ[K] (NewIndex r → K) where
  toFun := forward K r
  invFun := backward K r
  left_inv v := by
    funext i
    rcases i with (i | i) | ⟨⟩ <;>
      simp [forward, backward, pos, neg, middle, h2, ← mul_assoc]
  right_inv v := by
    funext i
    rcases i with i | (i | ⟨⟩) <;>
      simp [forward, backward, h2, ← mul_assoc]
  map_add' v w := by
    funext i
    rcases i with i | (i | ⟨⟩) <;> simp [forward, mul_add]
  map_smul' a v := by
    funext i
    rcases i with i | (i | ⟨⟩) <;> simp [forward, mul_left_comm]

theorem quadratic_forward (v : Index r → K) :
    quadOdd r K (basis K r h2 v) =
      4 * (∑ i : Fin r, v (pos r i) * v (neg r i)) + v (middle r) ^ 2 := by
  rw [quadOdd_apply]
  change (∑ i : Fin r, (2 * v (pos r i)) * (2 * v (neg r i))) + _ = _
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

private def autCongr {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) :
    (V ≃ₗ[K] V) ≃* (W ≃ₗ[K] W) where
  toFun g := (e.symm.trans g).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv g := by ext v; simp
  right_inv g := by ext v; simp
  map_mul' g h := by ext v; simp

def transport : (Mat K r)ˣ ≃* ((NewIndex r → K) ≃ₗ[K] (NewIndex r → K)) :=
  (toLinEquiv (Index r) K).trans (autCongr K (basis K r h2))

theorem transport_apply (g : (Mat K r)ˣ) (v : NewIndex r → K) :
    transport K r h2 g v =
      forward K r ((g : Mat K r) *ᵥ backward K r v) := rfl

private theorem coordinate_proof (i : Fin r) (hi : i.val + 1 < r) :
    i ≠ (⟨i.val + 1, hi⟩ : Fin r) := by
  intro h
  have hh := congrArg (fun j : Fin r => j.val) h
  change i.val = i.val + 1 at hh
  omega

theorem positive_chain (i : Fin r) (hi : i.val + 1 < r) (t : K) :
    transport K r h2 (rootTransvection K r false i t) =
      eichler (quadOdd r K) (Pi.single (.inr (.inl ⟨i.val + 1, hi⟩)) 1)
        (t • Pi.single (.inl i) 1) := by
  have hq : quadOdd r K (Pi.single (.inr (.inl (⟨i.val + 1, hi⟩ : Fin r))) 1) = 0 := by
    simp [quadOdd_apply, Pi.single_apply]
  have hp : QuadraticMap.polar (quadOdd r K)
      (Pi.single (.inr (.inl (⟨i.val + 1, hi⟩ : Fin r))) 1)
      (t • Pi.single (.inl i) 1) = 0 := by
    simp [polar_quadOdd, Pi.single_apply, coordinate_proof r i hi,
      (coordinate_proof r i hi).symm]
  ext v a
  rw [transport_apply, eichler_apply hq hp]
  rcases a with a | (a | ⟨⟩) <;>
    simp [forward, backward, rootTransvection_val, rootMatrix, rootSecond,
      positive, positiveSecond, hi, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.sub_mulVec, Matrix.single_mulVec, pos, neg, middle,
      polar_quadOdd_single_inl, polar_quadOdd_single_inr_inl,
      quadOdd_apply, QuadraticMap.polar_smul_right, QuadraticMap.map_smul,
      Pi.single_apply, Function.update_apply, Pi.zero_apply] <;>
      (try split_ifs) <;> field_simp [h2] <;> ring

theorem negative_chain (i : Fin r) (hi : i.val + 1 < r) (t : K) :
    transport K r h2 (rootTransvection K r true i t) =
      eichler (quadOdd r K) (Pi.single (.inr (.inl i)) 1)
        (t • Pi.single (.inl ⟨i.val + 1, hi⟩) 1) := by
  have hq : quadOdd r K (Pi.single (.inr (.inl i)) 1) = 0 := by
    simp [quadOdd_apply, Pi.single_apply]
  have hp : QuadraticMap.polar (quadOdd r K) (Pi.single (.inr (.inl i)) 1)
      (t • Pi.single (.inl (⟨i.val + 1, hi⟩ : Fin r)) 1) = 0 := by
    simp [polar_quadOdd, Pi.single_apply, coordinate_proof r i hi,
      (coordinate_proof r i hi).symm]
  ext v a
  rw [transport_apply, eichler_apply hq hp]
  rcases a with a | (a | ⟨⟩) <;>
    simp [forward, backward, rootTransvection_val, rootMatrix, rootSecond,
      negative, negativeSecond, hi, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.sub_mulVec, Matrix.single_mulVec, pos, neg, middle,
      polar_quadOdd_single_inl, polar_quadOdd_single_inr_inl,
      quadOdd_apply, QuadraticMap.polar_smul_right, QuadraticMap.map_smul,
      Pi.single_apply, Function.update_apply, Pi.zero_apply] <;>
      (try split_ifs) <;> field_simp [h2] <;> ring

theorem positive_short (i : Fin r) (hi : ¬ i.val + 1 < r) (t : K) :
    transport K r h2 (rootTransvection K r false i t) =
      eichler (quadOdd r K) (Pi.single (.inl i) 1)
        ((-t) • Pi.single (.inr (.inr ())) 1) := by
  have hq : quadOdd r K (Pi.single (.inl i) 1) = 0 := by
    simp [quadOdd_apply, Pi.single_apply]
  have hp : QuadraticMap.polar (quadOdd r K) (Pi.single (.inl i) 1)
      ((-t) • Pi.single (.inr (.inr ())) 1) = 0 := by
    simp [polar_quadOdd, Pi.single_apply]
  ext v a
  rw [transport_apply, eichler_apply hq hp]
  rcases a with a | (a | ⟨⟩) <;>
    simp [forward, backward, rootTransvection_val, rootMatrix, rootSecond,
      positive, positiveSecond, hi, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.sub_mulVec, Matrix.single_mulVec, pos, neg, middle,
      polar_quadOdd_single_inl, polar_quadOdd_single_inr_inr,
      quadOdd_apply, QuadraticMap.polar_smul_right, QuadraticMap.map_smul,
      Pi.single_apply, Function.update_apply, Pi.zero_apply] <;>
      (try split_ifs) <;> field_simp [h2] <;> ring

theorem negative_short (i : Fin r) (hi : ¬ i.val + 1 < r) (t : K) :
    transport K r h2 (rootTransvection K r true i t) =
      eichler (quadOdd r K) (Pi.single (.inr (.inl i)) 1)
        (t • Pi.single (.inr (.inr ())) 1) := by
  have hq : quadOdd r K (Pi.single (.inr (.inl i)) 1) = 0 := by
    simp [quadOdd_apply, Pi.single_apply]
  have hp : QuadraticMap.polar (quadOdd r K) (Pi.single (.inr (.inl i)) 1)
      (t • Pi.single (.inr (.inr ())) 1) = 0 := by
    simp [polar_quadOdd, Pi.single_apply]
  ext v a
  rw [transport_apply, eichler_apply hq hp]
  rcases a with a | (a | ⟨⟩) <;>
    simp [forward, backward, rootTransvection_val, rootMatrix, rootSecond,
      negative, negativeSecond, hi, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.sub_mulVec, Matrix.single_mulVec, pos, neg, middle,
      polar_quadOdd_single_inr_inl, polar_quadOdd_single_inr_inr,
      quadOdd_apply, QuadraticMap.polar_smul_right, QuadraticMap.map_smul,
      Pi.single_apply, Function.update_apply, Pi.zero_apply] <;>
      (try split_ifs) <;> field_simp [h2] <;> ring

end SymmetricSubgroupAsymptotics.TauCetiOddBElementaryCoordinates
