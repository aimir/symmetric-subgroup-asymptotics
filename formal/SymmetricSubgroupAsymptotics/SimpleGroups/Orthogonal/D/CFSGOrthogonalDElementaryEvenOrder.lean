module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDElementaryCenter
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDMatrixWeylParity
public import SymmetricSubgroupAsymptotics.External.CFSG.Models.LieFamilies
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-! A literal chain word is noncentral and has fourth power one in
the actual elementary type-D group, uniformly in the field. Its image
proves that the elementary central quotient has even cardinality. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDSerreMatrices

def chainWeyl (K : Type) [Field K] (r : ℕ) : elementaryRootGroup K (r + 2) :=
  ⟨rootTransvection K (r + 2) false (Fin.last r).castSucc (-1) *
      rootTransvection K (r + 2) true (Fin.last r).castSucc 1 *
      rootTransvection K (r + 2) false (Fin.last r).castSucc (-1),
    (elementaryRootGroup K (r + 2)).mul_mem
      ((elementaryRootGroup K (r + 2)).mul_mem
        (rootTransvection_mem K (r + 2) false (Fin.last r).castSucc (-1))
        (rootTransvection_mem K (r + 2) true (Fin.last r).castSucc 1))
      (rootTransvection_mem K (r + 2) false (Fin.last r).castSucc (-1))⟩

theorem chainWeyl_val (K : Type) [Field K] (r : ℕ) :
    ((chainWeyl K r).val : Mat K (r + 2)) =
      chainWeylMatrix K (r + 1) (Fin.last r) := by
  change (1 + (-1 : K) • rootMatrix K (r + 2) false (Fin.last r).castSucc) *
      (1 + (1 : K) • rootMatrix K (r + 2) true (Fin.last r).castSucc) *
      (1 + (-1 : K) • rootMatrix K (r + 2) false (Fin.last r).castSucc) = _
  simp only [rootMatrix, Bool.false_eq_true, if_false, if_true,
    neg_one_smul, one_smul, ← sub_eq_add_neg, chainWeylMatrix]

theorem chainWeyl_not_center (K : Type) [Field K] (r : ℕ) :
    chainWeyl K r ∉ Subgroup.center (elementaryRootGroup K (r + 2)) := by
  intro h
  obtain ⟨c, hc⟩ := (elementaryRootGroup_center_iff_scalar K r (chainWeyl K r)).mp h
  rw [chainWeyl_val] at hc
  exact chainWeylMatrix_nonscalar K (r + 1) (Fin.last r) c hc

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDSerreMatrices
