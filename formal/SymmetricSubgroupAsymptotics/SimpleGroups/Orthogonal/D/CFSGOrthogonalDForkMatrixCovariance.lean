import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDElementaryGroup
import SymmetricSubgroupAsymptotics.External.CFSG.Models.LieFamilies

/-! Uniform terminal-fork covariance in every D rank at least four.
The independent natural coordinate permutation swaps +e_(r-1) with
-e_(r-1). The proof splits the root INDEX into its two fork nodes and
the remaining chain; there is no enumeration over ranks or fields. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDForkMatrixCovariance
open CFSGOrthogonalDSerreMatrices
variable (r : ℕ) (hr : 4 ≤ r)

def last : Fin r := ⟨r-1,by omega⟩
def penultimate : Fin r := ⟨r-2,by omega⟩
def fork : Equiv.Perm (Index r) := Equiv.swap (Sum.inl (last r hr)) (Sum.inr (last r hr))

@[simp] theorem fork_symm : (fork r hr).symm = fork r hr := by
  exact Equiv.symm_swap _ _

@[simp] theorem fork_inl_last : fork r hr (Sum.inl (last r hr)) = Sum.inr (last r hr) :=
  Equiv.swap_apply_left _ _
@[simp] theorem fork_inr_last : fork r hr (Sum.inr (last r hr)) = Sum.inl (last r hr) :=
  Equiv.swap_apply_right _ _

theorem fork_inl_fixed (i : Fin r) (hi : i ≠ last r hr) : fork r hr (Sum.inl i) = Sum.inl i := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun he => hi (Sum.inl.inj he)
  · intro he; cases he

theorem fork_inr_fixed (i : Fin r) (hi : i ≠ last r hr) : fork r hr (Sum.inr i) = Sum.inr i := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro he; cases he
  · exact fun he => hi (Sum.inr.inj he)

private theorem penultimate_ne_last : penultimate r hr ≠ last r hr := by
  intro he
  have h := congrArg Fin.val he
  dsimp only [penultimate,last] at h
  omega

private theorem dTwist_penultimate : CFSG.Models.dTwist (penultimate r hr) = last r hr := by
  apply Fin.ext
  -- `delta` avoids realizing `dTwist.eq_1`, which CFSGSerreForkDiagram also realizes.
  delta CFSG.Models.dTwist
  simp [penultimate, last, show 2 ≤ r by omega]

private theorem dTwist_last : CFSG.Models.dTwist (last r hr) = penultimate r hr := by
  have hn : r-1 ≠ r-2 := by omega
  apply Fin.ext
  delta CFSG.Models.dTwist
  simp [penultimate, last, show 2 ≤ r by omega, hn]

variable (R : Type*) [CommRing R]

def forkMap (M : Mat R r) : Mat R r := M.submatrix (fork r hr) (fork r hr)

private theorem fork_involutive (x : Index r) : fork r hr (fork r hr x) = x := by
  simpa only [fork_symm] using (fork r hr).symm_apply_apply x

/-- Independent natural matrix automorphism, specified entirely by the
terminal coordinate permutation. -/
def forkRingEquiv : Mat R r ≃+* Mat R r where
  toFun := forkMap r hr R
  invFun := forkMap r hr R
  left_inv M := by
    ext x y
    change M (fork r hr (fork r hr x)) (fork r hr (fork r hr y)) = M x y
    rw [fork_involutive, fork_involutive]
  right_inv M := by
    ext x y
    change M (fork r hr (fork r hr x)) (fork r hr (fork r hr y)) = M x y
    rw [fork_involutive, fork_involutive]
  map_mul' M N := (Matrix.submatrix_mul_equiv M N (fork r hr) (fork r hr) (fork r hr)).symm
  map_add' _ _ := rfl

private theorem forkMap_sub (M N : Mat R r) :
    forkMap r hr R (M-N) = forkMap r hr R M - forkMap r hr R N := rfl

private theorem forkMap_single (i j : Index r) (c : R) :
    forkMap r hr R (Matrix.single i j c) =
      Matrix.single (fork r hr i) (fork r hr j) c := by
  simp only [forkMap, Matrix.submatrix_single_equiv, fork_symm]

private theorem positive_penultimate : positive R r (penultimate r hr) =
    Matrix.single (Sum.inl (penultimate r hr)) (Sum.inl (last r hr)) 1 -
      Matrix.single (Sum.inr (last r hr)) (Sum.inr (penultimate r hr)) 1 := by
  have hn : (penultimate r hr).val+1 < r := by dsimp only [penultimate]; omega
  have he : (⟨(penultimate r hr).val+1,hn⟩ : Fin r) = last r hr := by
    apply Fin.ext
    dsimp only [penultimate,last]
    omega
  rw [positive, dif_pos hn, he]

private theorem positive_last : positive R r (last r hr) =
    Matrix.single (Sum.inl (penultimate r hr)) (Sum.inr (last r hr)) 1 -
      Matrix.single (Sum.inl (last r hr)) (Sum.inr (penultimate r hr)) 1 := by
  have hn : ¬(last r hr).val+1 < r := by dsimp only [last]; omega
  have he : previous r (last r hr) = penultimate r hr := by
    apply Fin.ext
    dsimp only [previous,last,penultimate]
    omega
  rw [positive, dif_neg hn, he]

/-- The actual old node permutation is implemented by an independent
natural coordinate permutation, with its literal positive root constants. -/
theorem positive_fork (i : Fin r) :
    positive R r (CFSG.Models.dTwist i) = forkMap r hr R (positive R r i) := by
  by_cases hp : i = penultimate r hr
  · subst i
    rw [dTwist_penultimate, positive_last, positive_penultimate, forkMap_sub,
      forkMap_single, forkMap_single, fork_inl_last, fork_inr_last,
      fork_inl_fixed r hr _ (penultimate_ne_last r hr),
      fork_inr_fixed r hr _ (penultimate_ne_last r hr)]
  by_cases hl : i = last r hr
  · subst i
    rw [dTwist_last, positive_penultimate, positive_last, forkMap_sub,
      forkMap_single, forkMap_single, fork_inl_last, fork_inr_last,
      fork_inl_fixed r hr _ (penultimate_ne_last r hr),
      fork_inr_fixed r hr _ (penultimate_ne_last r hr)]
  have hpv : i.val ≠ r-2 := by
    intro he; apply hp; apply Fin.ext; exact he
  have hlv : i.val ≠ r-1 := by
    intro he; apply hl; apply Fin.ext; exact he
  have hn : i.val+1 < r := by have := i.isLt; omega
  have hnext : (⟨i.val+1,hn⟩ : Fin r) ≠ last r hr := by
    intro he
    have hh := congrArg Fin.val he
    dsimp only [last] at hh
    omega
  have hd : CFSG.Models.dTwist i = i := by
    simp [CFSG.Models.dTwist, show 2 ≤ r by omega, hpv, hlv]
  rw [hd, positive, dif_pos hn, forkMap_sub, forkMap_single, forkMap_single,
    fork_inl_fixed r hr i hl, fork_inr_fixed r hr i hl,
    fork_inl_fixed r hr _ hnext, fork_inr_fixed r hr _ hnext]

/-- Negative constants are retained by transpose, without sign choices. -/
theorem negative_fork (i : Fin r) :
    negative R r (CFSG.Models.dTwist i) = forkMap r hr R (negative R r i) := by
  ext x y
  exact congrArg (fun M : Mat R r => M y x) (positive_fork r hr R i)

theorem rootMatrix_fork (negative : Bool) (i : Fin r) :
    rootMatrix R r negative (CFSG.Models.dTwist i) =
      forkMap r hr R (rootMatrix R r negative i) := by
  cases negative
  · exact positive_fork r hr R i
  · exact negative_fork r hr R i

/-- Every literal root-element entry obeys the SAME terminal-fork formula
in every commutative coefficient ring, including characteristic two. -/
theorem rootTransvection_fork (negative : Bool) (i : Fin r) (t : R) (x y : Index r) :
    (rootTransvection R r negative (CFSG.Models.dTwist i) t : Mat R r) x y =
      (rootTransvection R r negative i t : Mat R r) (fork r hr x) (fork r hr y) := by
  have hm := congrArg (fun M : Mat R r => M x y) (rootMatrix_fork r hr R negative i)
  rw [rootTransvection_val,rootTransvection_val]
  simp only [Matrix.add_apply,Matrix.smul_apply]
  rw [hm]
  congr 1
  simp only [Matrix.one_apply, (fork r hr).injective.eq_iff]

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDForkMatrixCovariance
