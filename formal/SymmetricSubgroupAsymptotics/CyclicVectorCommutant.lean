import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! A constructive cyclic-vector certificate implies a commutative
commutant. The matrix-facing theorem requires a literal right inverse,
not an assumed characteristic/minimal polynomial or cyclicity claim. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix
namespace SymmetricSubgroupAsymptotics.CyclicVectorCommutant
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Expansion (f : Module.End K V) (v : V) (n : ℕ) where
  coeff : V → Fin n → K
  expand : ∀ w : V, ∑ i : Fin n, coeff w i • (f ^ i.val) v = w

theorem eq_polynomial {f : Module.End K V} {v : V} {n : ℕ}
    (C : Expansion f v n) (g : Module.End K V) (hgf : Commute g f) :
    g = ∑ i : Fin n, C.coeff (g v) i • f ^ i.val := by
  let P : Module.End K V := ∑ i : Fin n, C.coeff (g v) i • f ^ i.val
  have hPv : P v = g v := by
    simpa only [P, LinearMap.sum_apply, LinearMap.smul_apply] using C.expand (g v)
  have hPf : Commute P f := by
    change P * f = f * P
    simp only [P, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [((Commute.refl f).pow_left i.val).eq]
  change g = P
  apply LinearMap.ext
  intro w
  rw [← C.expand w, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  congr 1
  calc
    g ((f ^ i.val) v) = (f ^ i.val) (g v) := by
      exact congrArg (fun t : Module.End K V => t v) (hgf.pow_right i.val).eq
    _ = (f ^ i.val) (P v) := by rw [hPv]
    _ = P ((f ^ i.val) v) := by
      exact congrArg (fun t : Module.End K V => t v) (hPf.pow_right i.val).symm.eq

theorem commute {f : Module.End K V} {v : V} {n : ℕ}
    (C : Expansion f v n) (g h : Module.End K V)
    (hgf : Commute g f) (hhf : Commute h f) : Commute g h := by
  rw [eq_polynomial C g hgf]
  change (∑ i : Fin n, C.coeff (g v) i • f ^ i.val) * h =
    h * (∑ i : Fin n, C.coeff (g v) i • f ^ i.val)
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hhf.pow_right i.val).symm.eq]

def krylovMatrix {n : ℕ} (f : Module.End K (Fin n → K)) (v : Fin n → K) :
    Matrix (Fin n) (Fin n) K := fun i j => ((f ^ j.val) v) i

def expansionOfRightInverse {n : ℕ} (f : Module.End K (Fin n → K))
    (v : Fin n → K) (L : Matrix (Fin n) (Fin n) K)
    (hL : krylovMatrix f v * L = 1) : Expansion f v n where
  coeff w := L *ᵥ w
  expand w := by
    have heq : (∑ j : Fin n, (L *ᵥ w) j • (f ^ j.val) v) =
        krylovMatrix f v *ᵥ (L *ᵥ w) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, krylovMatrix]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    rw [heq, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]

theorem commute_of_right_inverse {n : ℕ} (f : Module.End K (Fin n → K))
    (v : Fin n → K) (L : Matrix (Fin n) (Fin n) K)
    (hL : krylovMatrix f v * L = 1) (g h : Module.End K (Fin n → K))
    (hgf : Commute g f) (hhf : Commute h f) : Commute g h :=
  commute (expansionOfRightInverse f v L hL) g h hgf hhf

theorem matrix_commute_of_right_inverse {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    (L : Matrix (Fin n) (Fin n) K)
    (hL : krylovMatrix A.toLin' v * L = 1)
    (X Y : Matrix (Fin n) (Fin n) K)
    (hXA : X * A = A * X) (hYA : Y * A = A * Y) : X * Y = Y * X := by
  have hg : Commute X.toLin' A.toLin' := by
    change X.toLin'.comp A.toLin' = A.toLin'.comp X.toLin'
    simpa only [← Matrix.toLin'_mul] using congrArg Matrix.toLin' hXA
  have hh : Commute Y.toLin' A.toLin' := by
    change Y.toLin'.comp A.toLin' = A.toLin'.comp Y.toLin'
    simpa only [← Matrix.toLin'_mul] using congrArg Matrix.toLin' hYA
  apply Matrix.toLin'.injective
  simpa only [Matrix.toLin'_mul, ← Module.End.mul_eq_comp] using
    (commute_of_right_inverse A.toLin' v L hL X.toLin' Y.toLin' hg hh).eq
end SymmetricSubgroupAsymptotics.CyclicVectorCommutant
