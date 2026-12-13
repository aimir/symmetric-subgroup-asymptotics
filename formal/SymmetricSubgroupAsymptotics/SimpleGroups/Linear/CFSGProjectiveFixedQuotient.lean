import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGProjectiveFixedCentralDefect
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCenterQuotientEquiv

/-! Actual quotient map from projectively fixed lifts onto fixed projective
classes. Surjectivity is proved by quotient representatives; no strict-lift
surjectivity is asserted. Its kernel is central and derived images are exact. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGProjectiveFixedQuotient
open CFSGProjectiveFixedCentralDefect
variable {G : Type*} [Group G] (phi : MulAut G)

def quotientAut : MulAut (G ⧸ Subgroup.center G) := CFSGCenterQuotientEquiv.equiv phi

def fixedClasses : Subgroup (G ⧸ Subgroup.center G) where
  carrier := {x | quotientAut phi x = x}
  one_mem' := map_one _
  mul_mem' := by intro a b ha hb; exact (map_mul _ a b).trans (congrArg₂ (· * ·) ha hb)
  inv_mem' := by intro a ha; exact (map_inv _ a).trans (congrArg Inv.inv ha)

def projection : lifts phi →* fixedClasses phi where
  toFun g := ⟨QuotientGroup.mk' (Subgroup.center G) g.val, by
    change (QuotientGroup.mk' (Subgroup.center G)) (phi g.val) = _
    exact g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)

theorem projection_surjective : Function.Surjective (projection phi) := by
  intro y
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y.val
  have hl : g ∈ lifts phi := by
    change (QuotientGroup.mk' (Subgroup.center G)) (phi g) = _
    change quotientAut phi ((QuotientGroup.mk' (Subgroup.center G)) g) = _
    rw [hg]
    exact y.property
  exact ⟨⟨g,hl⟩,Subtype.ext hg⟩

theorem projection_kernel_central : (projection phi).ker ≤ Subgroup.center (lifts phi) := by
  intro g hg
  have hq : (QuotientGroup.mk' (Subgroup.center G)) (g : G) = 1 :=
    congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  have hc : (g : G) ∈ Subgroup.center G := (QuotientGroup.eq_one_iff _).mp hq
  rw [Subgroup.mem_center_iff] at hc ⊢
  intro y
  exact Subtype.ext (hc y.val)

theorem derived_projection_image :
    (commutator (lifts phi)).map (projection phi) = commutator (fixedClasses phi) := by
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top,
    MonoidHom.range_eq_top.mpr (projection_surjective phi), commutator_def]

/-- Explicit surjection on derived groups, retaining actual subgroup types. -/
def derivedProjection : commutator (lifts phi) →* commutator (fixedClasses phi) :=
  ((projection phi).comp (commutator (lifts phi)).subtype).codRestrict _ (fun g => by
    rw [← derived_projection_image phi]
    exact ⟨g.val,g.property,rfl⟩)

theorem derivedProjection_surjective : Function.Surjective (derivedProjection phi) := by
  intro y
  have hy : (y : fixedClasses phi) ∈ (commutator (lifts phi)).map (projection phi) :=
    (derived_projection_image phi).ge y.property
  obtain ⟨g,hg,hgy⟩ := hy
  exact ⟨⟨g,hg⟩,Subtype.ext hgy⟩

end SymmetricSubgroupAsymptotics.CFSGProjectiveFixedQuotient
