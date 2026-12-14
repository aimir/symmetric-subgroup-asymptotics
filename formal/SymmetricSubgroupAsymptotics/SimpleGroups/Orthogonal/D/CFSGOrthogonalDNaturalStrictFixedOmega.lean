import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDNaturalFixedMatrixDescent
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDSpinElementaryImage
import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDOdd

/-! Strict fixed points of the INDEPENDENT natural elementary matrix group.
Its descended derived image is exactly the actual stated nonsplit Omega.
Projectively fixed classes are a subsequent step, not silently identified here. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDNaturalStrictFixedOmega
open CFSG.RankThree.PartTwo.Census.Carrier.SpinD
open CFSG.RankThree.PartTwo.Census.Carrier.SpinFrame
open TauCeti TauCeti.TypeDSpinCarrier
open scoped Matrix
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin CFSG.Assembly.LowTwoRank
open CFSGOrthogonalDSerreMatrices CFSGOrthogonalDSpinElementaryImage
open CFSGOrthogonalDNaturalFixedMatrixDescent
variable {m : ℕ} (hn : 4 ≤ m+1) {L : Type} [Field L] (theta : L →+* L)
    (S : Subfield L) (hS : ∀ x, x ∈ S ↔ theta x = x)
    (omega : L) (hne : omega ≠ theta omega) (hcycle : theta (theta omega) = omega)

/-- Literally natural elementary matrices fixed by coefficient map plus fork. -/
def strict (hn : 4 ≤ m+1) (theta : L →+* L) : Subgroup (GL (DI (m+1)) L) :=
  elementaryRootGroup L (m+1) ⊓ fixedMatrices m L theta

def toFixedMatrices : strict hn theta →* fixedMatrices m L theta :=
  Subgroup.inclusion inf_le_right

def descent : strict hn theta →* GL (MI m) S :=
  (descended m L theta S hS omega hne hcycle).comp (toFixedMatrices hn theta)

theorem map_descent (g : strict hn theta) :
    Matrix.GeneralLinearGroup.map S.subtype (descent hn theta S hS omega hne hcycle g) =
      conjGL (phi omega (theta omega) hne) g.val := by
  exact map_descended m L theta S hS omega hne hcycle (toFixedMatrices hn theta g)

theorem descent_injective : Function.Injective (descent hn theta S hS omega hne hcycle) :=
  (descended_injective m L theta S hS omega hne hcycle).comp (by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : fixedMatrices m L theta => (z : GL (DI (m+1)) L)) h)

private theorem omega_preserves {I : Type} [Fintype I] [DecidableEq I]
    (Q : (I → L) → L) {A : GL I L} (hA : A ∈ StatedOmega Q) :
    ∀ v, Q ((A : Matrix I I L) *ᵥ v) = Q v := by
  let H : Subgroup (GL I L) :=
    { carrier := {A | ∀ v, Q ((A : Matrix I I L) *ᵥ v) = Q v}
      one_mem' := fun v => by simp
      mul_mem' := fun {a b} ha hb v => by
        change Q (((a*b : GL I L) : Matrix I I L) *ᵥ v) = Q v
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, ha, hb]
      inv_mem' := fun {a} ha v => by
        have h := ha ((a⁻¹ : GL I L) *ᵥ v)
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec] at h
        exact h.symm }
  have hcl : Subgroup.closure {A : GL I L | ∀ v, Q ((A : Matrix I I L) *ᵥ v) = Q v} ≤ H :=
    (Subgroup.closure_le _).mpr (fun _ h => h)
  exact ((Subgroup.commutator_le_sup _ _).trans (sup_le hcl hcl)) hA

theorem descent_mem_isometries (g : strict hn theta) :
    descent hn theta S hS omega hne hcycle g ∈ Subgroup.closure {A : GL (MI m) S | ∀ v,
      StatedQuadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle)
        ((A : Matrix (MI m) (MI m) S) *ᵥ v) =
      StatedQuadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle) v} := by
  apply Subgroup.subset_closure
  intro v
  apply S.subtype_injective
  rw [← statedQuadMinus_map S.subtype (m+1) _ _ v,
    ← statedQuadMinus_map S.subtype (m+1) _ _ (_ *ᵥ v)]
  have hv : S.subtype ∘ (((descent hn theta S hS omega hne hcycle g : GL (MI m) S) :
      Matrix (MI m) (MI m) S) *ᵥ v) =
      ((conjGL (phi omega (theta omega) hne) g.val : GL (MI m) L) :
        Matrix (MI m) (MI m) L) *ᵥ (S.subtype ∘ v) := by
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec, ← map_descent hn theta S hS omega hne hcycle g]
    rfl
  rw [hv, conjGL_apply, statedQuadMinus_eq_plus theta S hS hne hcycle,
    statedQuadMinus_eq_plus theta S hS hne hcycle, LinearEquiv.apply_symm_apply]
  have hg : g.val ∈ StatedOmega (StatedQuadPlus (m+1) L) := by
    rw [← elementary_eq_statedOmega (m+1) hn L]
    exact g.property.1
  exact omega_preserves _ hg _

/-- The lower inclusion uses only actual Spin commutators, whose orthogonal
images lie in the independently identified natural elementary group. -/
theorem omega_le_descent_range [Finite S] :
    StatedOmega (StatedQuadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle)) ≤
      (descent hn theta S hS omega hne hcycle).range := by
  let T := twistedPoints hn theta
  let psi := psiS hn theta S hS hne hcycle T (mem_twistedPoints_iff hn theta)
  have hOmega := commutator_range_psiS hn theta S hS hne hcycle T (mem_twistedPoints_iff hn theta)
  intro y hy
  rw [← hOmega, ← Subgroup.map_top, ← Subgroup.map_commutator, ← commutator_def] at hy
  obtain ⟨g,hg,rfl⟩ := hy
  let alpha : T →* GL (DI (m+1)) L := (orthPoints (m+1) hn L).comp T.subtype
  have hmem : alpha g ∈ (commutator T).map alpha := ⟨g,hg,rfl⟩
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top] at hmem
  have hrange : alpha.range ≤ (orthPoints (m+1) hn L).range := by
    rintro _ ⟨z,rfl⟩; exact ⟨z.val,rfl⟩
  have hE : alpha g ∈ elementaryRootGroup L (m+1) := by
    rw [elementary_eq_derived_spin_image (m+1) hn L]
    exact Subgroup.commutator_mono hrange hrange hmem
  have hF : alpha g ∈ fixedMatrices m L theta := by
    change sigmaGL theta (alpha g) = alpha g
    apply Units.ext
    rw [coe_sigmaGL]
    exact (mem_twistedPoints_iff hn theta g.val).mp g.property
  let w : strict hn theta := ⟨alpha g,hE,hF⟩
  refine ⟨w,?_⟩
  apply Units.ext
  apply Matrix.map_injective (f := S.subtype) S.subtype_injective
  change ((Matrix.GeneralLinearGroup.map S.subtype
    (descent hn theta S hS omega hne hcycle w) : GL (MI m) L) : Matrix (MI m) (MI m) L) =
    ((Matrix.GeneralLinearGroup.map S.subtype
      (psiS hn theta S hS hne hcycle T (mem_twistedPoints_iff hn theta) g) :
        GL (MI m) L) : Matrix (MI m) (MI m) L)
  rw [map_descent, map_psiS, psiL_apply]
  rfl

theorem commutator_descent_range [Finite S] :
    ⁅(descent hn theta S hS omega hne hcycle).range,
      (descent hn theta S hS omega hne hcycle).range⁆ =
    StatedOmega (StatedQuadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle)) := by
  have hle : (descent hn theta S hS omega hne hcycle).range ≤ Subgroup.closure {A : GL (MI m) S | ∀ v,
      StatedQuadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle)
        ((A : Matrix (MI m) (MI m) S) *ᵥ v) =
      StatedQuadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle) v} := by
    rintro _ ⟨g,rfl⟩
    exact descent_mem_isometries hn theta S hS omega hne hcycle g
  apply le_antisymm (Subgroup.commutator_mono hle hle)
  have hperf := isPerfect_statedOmega_quadMinus (K := S) (n := m+1) hn
    (coef_irreducible theta S hS hcycle hne)
  have he : ⁅StatedOmega (StatedQuadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle)),
      StatedOmega (StatedQuadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle))⁆ =
      StatedOmega (StatedQuadMinus (m+1) S (coefB theta S hS hcycle) (coefC theta S hS hcycle)) := by
    rw [← Subgroup.map_subtype_commutator, hperf.commutator_eq_top, Subgroup.map_top,
      Subgroup.range_subtype]
  exact he.ge.trans (Subgroup.commutator_mono
    (omega_le_descent_range hn theta S hS omega hne hcycle)
    (omega_le_descent_range hn theta S hS omega hne hcycle))

/-- Completed strict-fixed derived/full-centre comparison, all characteristics. -/
def strictDerivedCentralEquiv [Finite S] : DerivedCentralQuotient (strict hn theta) ≃*
    StatedProj (StatedOmega (StatedQuadMinus (m+1) S
      (coefB theta S hS hcycle) (coefC theta S hS hcycle))) :=
  (dcqEquivOfInjective (descent hn theta S hS omega hne hcycle)
    (descent_injective hn theta S hS omega hne hcycle)
    (commutator_descent_range hn theta S hS omega hne hcycle)).trans
    (QuotientGroup.quotientMulEquivOfEq (center_statedOmega_quadMinus hn
      (coef_irreducible theta S hS hcycle hne)))

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDNaturalStrictFixedOmega
