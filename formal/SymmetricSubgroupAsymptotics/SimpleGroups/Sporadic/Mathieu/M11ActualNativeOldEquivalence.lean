import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M11ActualNativeAtlasPairYInverse
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M11OldPresentationCompleteCover
import CFSG.Sporadic.Bridge.M11
import SymmetricSubgroupAsymptotics.External.CFSG.Models.Presentations.M11
import Mathlib.SetTheory.Cardinal.Finite

/-! Source-only exact old Atlas -> actual native -> actual CHRR comparison.
No old-model simplicity/recognition or numerical hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.M11ActualNativeOldEquivalence
abbrev Native := ↥CFSG.Blueprint.NativeSporadic.M11
abbrev Old := CFSG.Models.Presentations.M11.Model

def nativeX : Native := ⟨CFSG.Sporadic.Bridge.M11.gen 0, CFSG.Sporadic.Bridge.M11.gen_mem 0⟩
def nativeY : Native := ⟨CFSG.Sporadic.Bridge.M11.gen 1, CFSG.Sporadic.Bridge.M11.gen_mem 1⟩
def x : Native := nativeX
def y : Native := nativeY⁻¹
def generators : Fin 2 → Native := fun i => if i=0 then x else y
@[simp] theorem generators_zero : generators 0=x := rfl
@[simp] theorem generators_one : generators 1=y := rfl

theorem relator_zero : x^2=1 := by
  apply Subtype.ext
  exact M11ActualNativeAtlasPairYInverse.relator_zero

theorem relator_one : y^4=1 := by
  apply Subtype.ext
  exact M11ActualNativeAtlasPairYInverse.relator_one

theorem relator_two : (x*y)^11=1 := by
  apply Subtype.ext
  exact M11ActualNativeAtlasPairYInverse.relator_two

theorem relator_three : (x*y^2)^6=1 := by
  apply Subtype.ext
  exact M11ActualNativeAtlasPairYInverse.relator_three

theorem relator_four :
    (((((((((((((((((x*y)*x)*y)*x)*((y⁻¹)^1))*x)*y)*x)*(y^2))*x)*((y⁻¹)^1))*x)*y)*x)*((y⁻¹)^1))*x)*((y⁻¹)^1))=1 := by
  apply Subtype.ext
  exact M11ActualNativeAtlasPairYInverse.relator_four

theorem all_relators : ∀ r ∈ CFSG.Models.Presentations.M11.relators,
    FreeGroup.lift generators r=1 := by
  intro r hr
  simp only [CFSG.Models.Presentations.M11.relators,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · simpa only [map_pow,FreeGroup.lift_apply_of,generators_zero] using relator_zero
  · simpa only [map_pow,FreeGroup.lift_apply_of,generators_one] using relator_one
  · simpa only [map_pow,map_mul,FreeGroup.lift_apply_of,generators_zero,generators_one]
      using relator_two
  · simpa only [map_pow,map_mul,FreeGroup.lift_apply_of,generators_zero,generators_one]
      using relator_three
  · simpa only [map_pow,map_mul,map_inv,FreeGroup.lift_apply_of,generators_zero,generators_one]
      using relator_four


def toNative : Old →* Native := PresentedGroup.toGroup all_relators
@[simp] theorem toNative_zero : toNative (PresentedGroup.of (0 : Fin 2)) = x := by
  simp [toNative, generators]
@[simp] theorem toNative_one : toNative (PresentedGroup.of (1 : Fin 2)) = y := by
  simp [toNative, generators]

theorem toNative_surjective : Function.Surjective toNative := by
  let R := toNative.range
  have hx : nativeX ∈ R := ⟨PresentedGroup.of (0 : Fin 2), toNative_zero⟩
  have hy : nativeY ∈ R := by
    refine ⟨(PresentedGroup.of (1 : Fin 2))⁻¹, ?_⟩
    simp only [map_inv, toNative_one, y, inv_inv]
  have hmap : CFSG.Blueprint.NativeSporadic.M11 ≤
      R.map CFSG.Blueprint.NativeSporadic.M11.subtype := by
    change Subgroup.closure {CFSG.Sporadic.Bridge.M11.gen 0,
      CFSG.Sporadic.Bridge.M11.gen 1} ≤ _
    apply (Subgroup.closure_le (R.map CFSG.Blueprint.NativeSporadic.M11.subtype)).mpr
    rintro z (rfl | rfl)
    · exact ⟨nativeX, hx, rfl⟩
    · exact ⟨nativeY, hy, rfl⟩
  intro g
  obtain ⟨z, hz, he⟩ := hmap g.property
  have heq : z = g := Subtype.ext he
  exact heq ▸ hz

theorem toNative_bijective : Function.Bijective toNative := by
  letI : Finite Old := M11OldCosetCover.finite_card_le.1
  apply toNative_surjective.bijective_of_nat_card_le
  exact M11OldCosetCover.finite_card_le.2.trans CFSG.Sporadic.Bridge.M11.le_card_native

def oldEquivNative : Old ≃* Native := MulEquiv.ofBijective toNative toNative_bijective

def actualEquivOld : TauCeti.SporadicName.M11.Group ≃* Old :=
  (Classical.choice CFSG.Sporadic.Bridge.M11.nonempty_mulEquiv).symm.trans
    oldEquivNative.symm

end SymmetricSubgroupAsymptotics.M11ActualNativeOldEquivalence
