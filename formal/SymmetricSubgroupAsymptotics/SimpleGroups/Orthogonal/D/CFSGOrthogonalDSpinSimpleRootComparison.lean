import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDSpinRootCoordinates
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDElementaryGroup

/-! Exact upstream Spin orthogonal images of BOTH signed simple roots.
The right side is the independently defined natural root transvection. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDSpinSimpleRootComparison
open CFSG.RankThree.PartTwo.Census.Carrier.SpinD
open CFSG.RankThree.PartTwo.Census.Carrier.SpinFrame
open TauCeti.TypeDSpinCarrier
open CFSGOrthogonalDSerreMatrices CFSGOrthogonalDSpinRootCoordinates
variable (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K]

private theorem root_coordinates (k : Fin n ⊕ Fin n) (x y : DI n)
    (hxy : bmD n x y = 0) (hq : qdD n x * qdD n y = 0)
    (hk : rootIntMatrix n hn k = gamD n x * gamD n y) (t : K) :
    ((orthPoints n hn K (rootSubgroupPoints n hn k K (Multiplicative.ofAdd t)) :
      Matrix.GeneralLinearGroup (DI n) K) : Matrix (DI n) (DI n) K) =
      1 + t • (Matrix.single x (CFSGOrthogonalDSpinRootCoordinates.flip n y) 1 - Matrix.single y (CFSGOrthogonalDSpinRootCoordinates.flip n x) 1) := by
  rw [coe_orthPoints, coe_rootSubgroupPoints_eq n hn hxy hq hk]
  exact rootUnit_sparse n K x y hxy hq t

theorem positive_coordinates (i : Fin n) (t : K) :
    ((orthPoints n hn K (rootSubgroupPoints n hn (.inl i) K (Multiplicative.ofAdd t)) :
      Matrix.GeneralLinearGroup (DI n) K) : Matrix (DI n) (DI n) K) =
      1 + t • positive K n i := by
  by_cases hi : i.val+1 < n
  · simpa only [positive, dite_eq_left hi, CFSGOrthogonalDSpinRootCoordinates.flip] using
      root_coordinates n hn K (.inl i) (.inl i) (.inr ⟨i.val+1,hi⟩)
        (bmD_inl_inr_eq_zero n (fin_succ_ne n i hi)) rfl
        (rootIntMatrix_inl_lt n hn i hi) t
  · have e : i = ⟨n-1, by omega⟩ := Fin.ext (by have := i.isLt; simp only; omega)
    rw [e]
    have hp : previous n (⟨n-1, by omega⟩ : Fin n) = (⟨n-2, by omega⟩ : Fin n) := by
      apply Fin.ext; dsimp only [previous]; omega
    have hl : ¬ (⟨n-1, by omega⟩ : Fin n).val+1 < n := by simp only; omega
    simpa only [positive, dite_eq_right hl, hp, CFSGOrthogonalDSpinRootCoordinates.flip] using
      root_coordinates n hn K (.inl ⟨n-1, by omega⟩) (.inl ⟨n-2, by omega⟩)
        (.inl ⟨n-1, by omega⟩) rfl rfl (rootIntMatrix_inl_fork n hn) t

theorem negative_coordinates (i : Fin n) (t : K) :
    ((orthPoints n hn K (rootSubgroupPoints n hn (.inr i) K (Multiplicative.ofAdd t)) :
      Matrix.GeneralLinearGroup (DI n) K) : Matrix (DI n) (DI n) K) =
      1 + t • negative K n i := by
  by_cases hi : i.val+1 < n
  · simpa only [negative, positive, dite_eq_left hi, Matrix.transpose_sub,
      Matrix.transpose_single, CFSGOrthogonalDSpinRootCoordinates.flip] using
      root_coordinates n hn K (.inr i) (.inl ⟨i.val+1,hi⟩) (.inr i)
        (bmD_inl_inr_eq_zero n (fin_succ_ne n i hi).symm) rfl
        (rootIntMatrix_inr_lt n hn i hi) t
  · have e : i = ⟨n-1, by omega⟩ := Fin.ext (by have := i.isLt; simp only; omega)
    rw [e]
    have hp : previous n (⟨n-1, by omega⟩ : Fin n) = (⟨n-2, by omega⟩ : Fin n) := by
      apply Fin.ext; dsimp only [previous]; omega
    have hl : ¬ (⟨n-1, by omega⟩ : Fin n).val+1 < n := by simp only; omega
    simpa only [negative, positive, dite_eq_right hl, hp, Matrix.transpose_sub,
      Matrix.transpose_single, CFSGOrthogonalDSpinRootCoordinates.flip] using
      root_coordinates n hn K (.inr ⟨n-1, by omega⟩) (.inr ⟨n-1, by omega⟩)
        (.inr ⟨n-2, by omega⟩) rfl rfl (rootIntMatrix_inr_fork n hn) t

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDSpinSimpleRootComparison
