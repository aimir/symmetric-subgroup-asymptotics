import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A projectively fixed lift need not be strictly fixed. Its central defect
is a homomorphism, so the derived subgroup of all such lifts is strictly fixed.
This is uniform in characteristic and makes no lifting-surjectivity claim. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGProjectiveFixedCentralDefect
variable {G : Type*} [Group G] (phi : MulAut G)

/-- Literal inverse image of projective fixed points, expressed without choosing lifts. -/
def lifts : Subgroup G where
  carrier := {g | (QuotientGroup.mk' (Subgroup.center G)) (phi g) =
    (QuotientGroup.mk' (Subgroup.center G)) g}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp only [map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    simp only [map_inv, ha]

theorem defect_mem_center (g : lifts phi) :
    (g : G)⁻¹ * phi g ∈ Subgroup.center G := by
  apply (QuotientGroup.eq_one_iff _).mp
  change (QuotientGroup.mk' (Subgroup.center G)) ((g : G)⁻¹ * phi g) = 1
  rw [map_mul, map_inv, g.property, inv_mul_cancel]

/-- Central defect of a projectively fixed representative. -/
def delta : lifts phi →* Subgroup.center G where
  toFun g := ⟨(g : G)⁻¹ * phi g, defect_mem_center phi g⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' g h := by
    apply Subtype.ext
    have hc := Subgroup.mem_center_iff.mp (defect_mem_center phi g)
    simp only [Subgroup.coe_mul, map_mul, mul_inv_rev]
    calc (h : G)⁻¹ * (g : G)⁻¹ * (phi g * phi h)
        = (h : G)⁻¹ * ((g : G)⁻¹ * phi g) * phi h := by simp only [mul_assoc]
      _ = ((g : G)⁻¹ * phi g) * (h : G)⁻¹ * phi h := by rw [hc]
      _ = ((g : G)⁻¹ * phi g) * ((h : G)⁻¹ * phi h) := by simp only [mul_assoc]

theorem derived_lifts_strictly_fixed (g : lifts phi) (hg : g ∈ commutator (lifts phi)) :
    phi (g : G) = (g : G) := by
  have h := Abelianization.commutator_subset_ker (delta phi) hg
  rw [MonoidHom.mem_ker] at h
  have h' : (g : G)⁻¹ * phi g = 1 := congrArg Subtype.val h
  calc phi (g : G) = (g : G) * ((g : G)⁻¹ * phi g) := by simp
    _ = g := by rw [h', mul_one]

end SymmetricSubgroupAsymptotics.CFSGProjectiveFixedCentralDefect
