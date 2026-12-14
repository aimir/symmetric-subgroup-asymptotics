import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDNaturalStrictKernel
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGProjectiveFixedQuotient
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreFixedModelEquivalence
import Mathlib.Algebra.CharP.Two

/-! Characteristic two: the SAME natural elementary centre is trivial,
so projectively fixed lifts are strictly fixed and the quotient projection
is genuinely bijective. No odd-characteristic index bound is imported. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDProjectiveFixedOmegaTwo
open TauCeti
open CFSG.LieType.Universal.Spin CFSG.Assembly.LowTwoRank
open CFSG.RankThree.PartTwo.Census.Carrier.SpinD
open CFSG.RankThree.PartTwo.Census.Carrier.SpinFrame
open CFSGOrthogonalDSerreMatrices CFSGOrthogonalDNaturalStrictKernel
open CFSGOrthogonalDIndexCenterCard CFSGOrthogonalDCenterCardinality
open CFSGOrthogonalDNaturalStrictFixedOmega CFSGProjectiveFixedCentralDefect CFSGProjectiveFixedQuotient
variable (L : Type) [Field L] [Finite L] [CharP L 2] (s : ℕ) (theta : L ≃+* L)
    (S : Subfield L) [Finite S] (hS : ∀ x, x ∈ S ↔ theta x = x)
    (omega : L) (hne : omega ≠ theta omega) (hcycle : theta (theta omega) = omega)

/-- This copies only the narrow scalar-centre argument, avoiding unrelated
quantitative characteristic-two imports. -/
theorem natural_center_eq_bot : Subgroup.center (elementaryRootGroup L (s+4)) = ⊥ := by
  have he (u : Subgroup.center (elementaryRootGroup L (s+4))) : centerEntry L s u = 1 := by
    rcases centerEntry_eq_one_or_neg_one L s u with h | h
    · exact h
    · exact h.trans (CharTwo.neg_eq (1 : L))
  apply bot_unique
  intro g hg
  have hh : (⟨g,hg⟩ : Subgroup.center (elementaryRootGroup L (s+4))) = 1 :=
    centerEntry_injective L s ((he ⟨g,hg⟩).trans (he 1).symm)
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hh)

theorem lifts_strict (g : (lifts (elementaryAut L s theta))) : (elementaryAut L s theta) g.val = g.val := by
  have hc := defect_mem_center (elementaryAut L s theta) g
  rw [natural_center_eq_bot L s, Subgroup.mem_bot] at hc
  have he : g.val = (elementaryAut L s theta) g.val := inv_mul_eq_one.mp hc
  exact he.symm

def liftsEquivStrict : (lifts (elementaryAut L s theta)) ≃* (strict (by omega : 4 ≤ (s+3)+1) theta.toRingHom) where
  toFun g := ⟨g.val.val,g.val.property,
    (elementaryAut_eq_iff_matrix_fixed L s theta g.val).mp (lifts_strict L s theta g)⟩
  invFun w := by
    let g : elementaryRootGroup L (s+4) := ⟨w.val,w.property.1⟩
    have hg := (elementaryAut_eq_iff_matrix_fixed L s theta g).mpr w.property.2
    exact ⟨g, by
      change (QuotientGroup.mk' (Subgroup.center (elementaryRootGroup L (s+4))))
        ((elementaryAut L s theta) g) = _
      rw [hg]⟩
  left_inv g := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv w := Subtype.ext rfl
  map_mul' a b := Subtype.ext rfl

theorem projection_injective : Function.Injective (projection (elementaryAut L s theta)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro g hg
  have hq : (QuotientGroup.mk' (Subgroup.center (elementaryRootGroup L (s+4)))) g.val = 1 :=
    congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  have hc := (QuotientGroup.eq_one_iff _).mp hq
  rw [natural_center_eq_bot L s, Subgroup.mem_bot] at hc
  exact Subgroup.mem_bot.mpr (Subtype.ext hc)

def liftsEquivProjectiveFixed : (lifts (elementaryAut L s theta)) ≃* fixedClasses (elementaryAut L s theta) :=
  MulEquiv.ofBijective (projection (elementaryAut L s theta))
    ⟨projection_injective L s theta,projection_surjective (elementaryAut L s theta)⟩

def projectiveFixedDerivedCentralEquiv :
    DerivedCentralQuotient (fixedClasses (elementaryAut L s theta)) ≃*
      StatedProj (StatedOmega (StatedQuadMinus (s+4) S
        (coefB theta.toRingHom S hS hcycle) (coefC theta.toRingHom S hS hcycle))) :=
  (CFSGCenterQuotientEquiv.equiv (CFSGSerreFixedModelEquivalence.derivedEquiv
    ((liftsEquivProjectiveFixed L s theta).symm.trans (liftsEquivStrict L s theta)))).trans
    (strictDerivedCentralEquiv (by omega : 4 ≤ (s+3)+1) theta.toRingHom S hS omega hne hcycle)

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDProjectiveFixedOmegaTwo
