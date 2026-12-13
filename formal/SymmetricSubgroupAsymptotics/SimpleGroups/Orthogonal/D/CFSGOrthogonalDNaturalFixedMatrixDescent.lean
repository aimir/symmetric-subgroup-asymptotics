import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDForm

/-! Independent natural-matrix graph-field descent. The domain is literally
fixed GL matrices, not a renamed Spin carrier. No characteristic restriction. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDNaturalFixedMatrixDescent
open CFSG.RankThree.PartTwo.Census.Carrier.SpinD
open CFSG.RankThree.PartTwo.Census.Carrier.SpinFrame
variable (m : ℕ) (L : Type) [Field L] (theta : L →+* L)

def graphFieldHom : GL (DI (m+1)) L →* GL (DI (m+1)) L :=
  ((tauM m).reindexGL L).toMonoidHom.comp (Matrix.GeneralLinearGroup.map theta)

theorem coe_graphFieldHom (g : GL (DI (m+1)) L) :
    ((graphFieldHom m L theta g : GL (DI (m+1)) L) :
      Matrix (DI (m+1)) (DI (m+1)) L) =
    ((g : Matrix (DI (m+1)) (DI (m+1)) L).map theta).submatrix
      (tauM m) (tauM m) := by
  rw [graphFieldHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Equiv.coe_reindexGL, Equiv.symm_swap]
  rfl

def fixedMatrices : Subgroup (GL (DI (m+1)) L) where
  carrier := {g | graphFieldHom m L theta g = g}
  one_mem' := map_one _
  mul_mem' := by intro a b ha hb; exact (map_mul _ a b).trans (congrArg₂ (· * ·) ha hb)
  inv_mem' := by intro a ha; exact (map_inv _ a).trans (congrArg Inv.inv ha)

theorem fixed_matrix_coordinates (g : fixedMatrices m L theta) :
    (((g.val : GL (DI (m+1)) L) : Matrix (DI (m+1)) (DI (m+1)) L).map theta).submatrix
      (tauM m) (tauM m) = (g.val : Matrix (DI (m+1)) (DI (m+1)) L) := by
  have h := congrArg (fun A : GL (DI (m+1)) L =>
    (A : Matrix (DI (m+1)) (DI (m+1)) L)) g.property
  rw [coe_graphFieldHom] at h
  exact h

variable (S : Subfield L) (hS : ∀ x, x ∈ S ↔ theta x = x)
    (omega : L) (hne : omega ≠ theta omega) (hcycle : theta (theta omega) = omega)

def conjugated : fixedMatrices m L theta →* GL (MI m) L :=
  (conjGL (phi omega (theta omega) hne)).comp (fixedMatrices m L theta).subtype

include hS hcycle in
theorem conjugated_entry_mem (g : fixedMatrices m L theta) (i j : MI m) :
    ((conjugated m L theta omega hne g : GL (MI m) L) : Matrix (MI m) (MI m) L) i j ∈ S := by
  apply (hS _).mpr
  exact map_conjGL_entry (phi omega (theta omega) hne) theta (tauM m)
    (Equiv.symm_swap _ _) (fun v => phiV_comp omega (theta omega) theta rfl hcycle v)
    g.val (fixed_matrix_coordinates m L theta g) i j

/-- Actual entrywise descent of the independently defined natural matrices. -/
def descended : fixedMatrices m L theta →* GL (MI m) S :=
  liftGL S (conjugated m L theta omega hne)
    (conjugated_entry_mem m L theta S hS omega hne hcycle)

theorem map_descended (g : fixedMatrices m L theta) :
    Matrix.GeneralLinearGroup.map S.subtype
      (descended m L theta S hS omega hne hcycle g) =
    conjGL (phi omega (theta omega) hne) g.val :=
  map_liftGL S (conjugated m L theta omega hne)
    (conjugated_entry_mem m L theta S hS omega hne hcycle) g

theorem descended_injective : Function.Injective
    (descended m L theta S hS omega hne hcycle) :=
  liftGL_injective S (conjugated m L theta omega hne)
    (conjugated_entry_mem m L theta S hS omega hne hcycle)
    ((conjGL_injective _).comp Subtype.val_injective)

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDNaturalFixedMatrixDescent
