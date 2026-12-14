import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSerreQuadraticCanonicalRoots
import CFSG.Adapters.TauCetiExceptional.GeckEntries
import CFSG.Adapters.TauCetiExceptional.FrameworkTransport
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Coefficient-preserving comparison of a genuine integral quadratic
root datum with the ACTUAL native Geck root subgroups. Only rational
simple-generator matrix equality is needed: integral divided powers are
then equal before arbitrary base change. No division occurs in K. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.TauCetiQuadraticGeckRootComparison
open TauCeti CFSGSerreQuadraticMatrix
variable {t : DynkinType} {ht : t.Valid}
    {A : Matrix (Fin t.rank) (Fin t.rank) ℤ}
    {I : Type} [Fintype I] [DecidableEq I] (D : Data A I)

def coefficient (neg : Bool) (i : Fin t.rank) : ℕ → Matrix I I ℤ
  | 0 => 1
  | 1 => integerRoot D neg i
  | 2 => D.integerSecond neg i
  | _ + 3 => 0

private theorem root_cube (neg : Bool) (i : Fin t.rank) :
    fieldRoot D ℚ neg i ^ 3 = 0 := by
  calc
    fieldRoot D ℚ neg i ^ 3 = fieldRoot D ℚ neg i *
        (fieldRoot D ℚ neg i * fieldRoot D ℚ neg i) := by noncomm_ring
    _ = fieldRoot D ℚ neg i * (fieldSecond D ℚ neg i + fieldSecond D ℚ neg i) := by
      rw [fieldRoot_square]
    _ = 0 := by rw [mul_add, fieldRoot_mul_second, add_zero]

/-- True integral coefficients of every rational divided power. -/
theorem rational_dividedPower (neg : Bool) (i : Fin t.rank) (k : ℕ) :
    Associative.dividedPower k (fieldRoot D ℚ neg i) =
      (Int.castRingHom ℚ).mapMatrix (coefficient D neg i k) := by
  rcases k with _ | _ | _ | k
  · simp [Associative.dividedPower_def, coefficient]
  · simp [Associative.dividedPower_def, coefficient, fieldRoot]
  · ext x y
    have h := congrArg (fun M : Matrix I I ℚ => M x y) (fieldRoot_square D ℚ neg i)
    simp only [Matrix.add_apply] at h
    simp only [Associative.dividedPower_def, coefficient, Matrix.smul_apply]
    change (2 : ℚ)⁻¹ * (fieldRoot D ℚ neg i ^ 2) x y = fieldSecond D ℚ neg i x y
    rw [pow_two]
    rw [h]
    ring
  · rw [Associative.dividedPower_def,
      pow_eq_zero_of_le (show 3 ≤ k + 3 by omega) (root_cube D neg i)]
    simp [coefficient]

variable (p : I ≃ t.GeckIndex ht)
    (hroot : ∀ neg i x y,
      (((t.lieBasis ht).rootGenerator (if neg then Sum.inr i else Sum.inl i) :
        Matrix (t.GeckIndex ht) (t.GeckIndex ht) ℚ) (p x) (p y)) =
          fieldRoot D ℚ neg i x y)

include hroot in
private theorem native_power (neg : Bool) (i : Fin t.rank) (k : ℕ) (x y : I) :
    (((t.lieBasis ht).rootGenerator (if neg then Sum.inr i else Sum.inl i) :
      Matrix (t.GeckIndex ht) (t.GeckIndex ht) ℚ) ^ k) (p x) (p y) =
        (fieldRoot D ℚ neg i ^ k) x y := by
  induction k generalizing x y with
  | zero => simp [Matrix.one_apply, p.injective.eq_iff]
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp p]
    exact Finset.sum_congr rfl fun z _ => by rw [hroot, ih]

include hroot in
/-- Exact same native root unit after the actual coordinate permutation.
The result holds in characteristic two and three because the comparison
is made in the integer divided-power coefficients first. -/
theorem native_root_entry (K : Type) [CommRing K] (neg : Bool) (i : Fin t.rank) (c : K)
    (r s : Fin (t.geckDim ht)) :
    ((t.geckRootSubgroupPoints ht (if neg then Sum.inr i else Sum.inl i) K
      (Multiplicative.ofAdd c) : Matrix.GeneralLinearGroup (Fin (t.geckDim ht)) K) :
        Matrix (Fin (t.geckDim ht)) (Fin (t.geckDim ht)) K) r s =
      (canonicalRoot D K neg i c : Matrix I I K)
        (p.symm ((Fintype.equivFin (t.GeckIndex ht)).symm r))
        (p.symm ((Fintype.equivFin (t.GeckIndex ht)).symm s)) := by
  let x := p.symm ((Fintype.equivFin (t.GeckIndex ht)).symm r)
  let y := p.symm ((Fintype.equivFin (t.GeckIndex ht)).symm s)
  rw [CFSG.TauCetiBridge.GeckEntries.entry_eq_sum
    (if neg then Sum.inr i else Sum.inl i) K c r s
    (fun k => coefficient D neg i k x y)
    (fun k => ?_) (fun k hk => ?_)]
  · rw [canonicalRoot_val]
    simp [coefficient, Finset.sum_range_succ, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, fieldRoot, fieldSecond, x, y]
  · rw [Associative.dividedPower_def, Matrix.smul_apply]
    have hpow := native_power D p hroot neg i k x y
    dsimp only [x, y] at hpow
    simp only [p.apply_symm_apply] at hpow
    rw [hpow]
    change (Associative.dividedPower k (fieldRoot D ℚ neg i)) x y = _
    rw [rational_dividedPower]
    rfl
  · rcases k with _ | _ | _ | k <;> simp_all [coefficient]

/-- Actual ambient matrix-coordinate equivalence, not an independently
chosen isomorphism of named groups. -/
def ambientEquiv (K : Type) [CommRing K] :
    (Matrix I I K)ˣ ≃* Matrix.GeneralLinearGroup (Fin (t.geckDim ht)) K :=
  Units.mapEquiv (Matrix.reindexRingEquiv K
    (p.trans (Fintype.equivFin (t.GeckIndex ht)))).toMulEquiv

include hroot in
theorem ambientEquiv_root (K : Type) [CommRing K] (neg : Bool) (i : Fin t.rank) (c : K) :
    ambientEquiv p K (canonicalRoot D K neg i c) =
      (t.geckRootSubgroupPoints ht (if neg then Sum.inr i else Sum.inl i) K
        (Multiplicative.ofAdd c) : Matrix.GeneralLinearGroup (Fin (t.geckDim ht)) K) := by
  apply Units.ext
  ext r s
  change (canonicalRoot D K neg i c : Matrix I I K)
      (p.symm ((Fintype.equivFin (t.GeckIndex ht)).symm r))
      (p.symm ((Fintype.equivFin (t.GeckIndex ht)).symm s)) = _
  exact (native_root_entry D p hroot K neg i c r s).symm

include hroot in
theorem map_canonical_eq_geck (K : Type) [Field K] :
    (canonicalElementaryGroup D K).map (ambientEquiv p K).toMonoidHom =
      CFSG.TauCetiBridge.geckElementary t ht K := by
  rw [canonicalElementaryGroup, elementaryGroup,
    CFSGSerreSquareZeroMatrix.elementaryGroup, MonoidHom.map_closure,
    CFSG.TauCetiBridge.geckElementary]
  congr 1
  ext g
  constructor
  · rintro ⟨u, ⟨neg, i, c, rfl⟩, rfl⟩
    exact ⟨if neg then Sum.inr i else Sum.inl i, Multiplicative.ofAdd c,
      ambientEquiv_root D p hroot K neg i c⟩
  · rintro ⟨i | i, u, rfl⟩
    · exact ⟨canonicalRoot D K false i u.toAdd, ⟨false, i, u.toAdd, rfl⟩,
        ambientEquiv_root D p hroot K false i u.toAdd⟩
    · exact ⟨canonicalRoot D K true i u.toAdd, ⟨true, i, u.toAdd, rfl⟩,
        ambientEquiv_root D p hroot K true i u.toAdd⟩

/-- Coordinate-retaining elementary-group equivalence from actual root
matrices and actual integer divided powers. -/
def canonicalEquivGeck (K : Type) [Field K] :
    canonicalElementaryGroup D K ≃* CFSG.TauCetiBridge.geckElementary t ht K :=
  ((ambientEquiv p K).subgroupMap (canonicalElementaryGroup D K)).trans
    (MulEquiv.subgroupCongr (map_canonical_eq_geck D p hroot K))

end SymmetricSubgroupAsymptotics.TauCetiQuadraticGeckRootComparison
