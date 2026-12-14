import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M12ActualNativeAtlasDirect
import CFSG.Sporadic.Bridge.M12
import SymmetricSubgroupAsymptotics.External.CFSG.Models.Presentations.M12
import Mathlib.SetTheory.Cardinal.Finite

/-! Source-only exact old Atlas -> actual native -> actual CHRR comparison.
The map/onto proof has no hypotheses. Equivalence endpoints explicitly require
the independent old finite/cardinality upper bound; no old simplicity is used. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.M12ActualNativeOldMap
abbrev Native := ↥CFSG.Blueprint.NativeSporadic.M12
abbrev Old := CFSG.Models.Presentations.M12.Model

def nativeX : Native := ⟨CFSG.Sporadic.Bridge.M12.gen 0, CFSG.Sporadic.Bridge.M12.gen_mem 0⟩
def nativeY : Native := ⟨CFSG.Sporadic.Bridge.M12.gen 1, CFSG.Sporadic.Bridge.M12.gen_mem 1⟩
def x : Native := nativeX
def y : Native := nativeY
def generators : Fin 2 → Native := fun i => if i=0 then x else y
@[simp] theorem generators_zero : generators 0=x := rfl
@[simp] theorem generators_one : generators 1=y := rfl

private theorem coe_x : (x : Equiv.Perm (Fin 12)) = M12ActualNativeAtlasDirect.x := by
  rfl
private theorem coe_y : (y : Equiv.Perm (Fin 12)) = M12ActualNativeAtlasDirect.y := by
  rfl

theorem relator_zero : x^2=1 := by
  apply Subtype.ext
  simpa only [CFSG.Models.commWord, pow_one, Subgroup.coe_pow,
    Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, coe_x, coe_y] using M12ActualNativeAtlasDirect.relator0

theorem relator_one : y^3=1 := by
  apply Subtype.ext
  simpa only [CFSG.Models.commWord, pow_one, Subgroup.coe_pow,
    Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, coe_x, coe_y] using M12ActualNativeAtlasDirect.relator1

theorem relator_two : (x*y)^11=1 := by
  apply Subtype.ext
  simpa only [CFSG.Models.commWord, pow_one, Subgroup.coe_pow,
    Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, coe_x, coe_y] using M12ActualNativeAtlasDirect.relator2

theorem relator_three : (CFSG.Models.commWord x y)^6=1 := by
  apply Subtype.ext
  simpa only [CFSG.Models.commWord, pow_one, Subgroup.coe_pow,
    Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, coe_x, coe_y] using M12ActualNativeAtlasDirect.relator3

theorem relator_four : (x*y*x*y*x*((y⁻¹)^1))^6=1 := by
  apply Subtype.ext
  simpa only [CFSG.Models.commWord, pow_one, Subgroup.coe_pow,
    Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, coe_x, coe_y] using M12ActualNativeAtlasDirect.relator4

theorem relator_five : (CFSG.Models.commWord x ((y*x)*y))^5=1 := by
  apply Subtype.ext
  simpa only [CFSG.Models.commWord, pow_one, Subgroup.coe_pow,
    Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, coe_x, coe_y] using M12ActualNativeAtlasDirect.relator5

theorem all_relators : ∀ r ∈ CFSG.Models.Presentations.M12.relators,
    FreeGroup.lift generators r = 1 := by
  intro r hr
  simp only [CFSG.Models.Presentations.M12.relators, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [map_pow, FreeGroup.lift_apply_of, generators_zero] using relator_zero
  · simpa only [map_pow, FreeGroup.lift_apply_of, generators_one] using relator_one
  · simpa only [map_pow, map_mul, FreeGroup.lift_apply_of, generators_zero, generators_one]
      using relator_two
  · simpa only [CFSG.Models.commWord, map_pow, map_mul, map_inv, FreeGroup.lift_apply_of,
      generators_zero, generators_one] using relator_three
  · simpa only [map_pow, map_mul, map_inv, FreeGroup.lift_apply_of,
      generators_zero, generators_one] using relator_four
  · simpa only [CFSG.Models.commWord, map_pow, map_mul, map_inv, FreeGroup.lift_apply_of,
      generators_zero, generators_one] using relator_five

def toNative : Old →* Native := PresentedGroup.toGroup all_relators
@[simp] theorem toNative_zero : toNative (PresentedGroup.of (0 : Fin 2)) = x := by
  simp [toNative, generators]
@[simp] theorem toNative_one : toNative (PresentedGroup.of (1 : Fin 2)) = y := by
  simp [toNative, generators]

theorem toNative_surjective : Function.Surjective toNative := by
  let R := toNative.range
  have hx : nativeX ∈ R := ⟨PresentedGroup.of (0 : Fin 2), toNative_zero⟩
  have hy : nativeY ∈ R := ⟨PresentedGroup.of (1 : Fin 2), toNative_one⟩
  have hmap : CFSG.Blueprint.NativeSporadic.M12 ≤
      R.map CFSG.Blueprint.NativeSporadic.M12.subtype := by
    change Subgroup.closure {CFSG.Sporadic.Bridge.M12.gen 0,
      CFSG.Sporadic.Bridge.M12.gen 1} ≤ _
    apply (Subgroup.closure_le (R.map CFSG.Blueprint.NativeSporadic.M12.subtype)).mpr
    rintro z (rfl | rfl)
    · exact ⟨nativeX, hx, rfl⟩
    · exact ⟨nativeY, hy, rfl⟩
  intro g
  obtain ⟨z, hz, he⟩ := hmap g.property
  have heq : z = g := Subtype.ext he
  exact heq ▸ hz

/-- This input is exactly the independent old-presentation cover target.
The map and its surjectivity above have no finiteness/cardinality premise. -/
theorem toNative_bijective_of_bound
    (h : Finite Old ∧ Nat.card Old ≤ 95040) : Function.Bijective toNative := by
  letI : Finite Old := h.1
  apply toNative_surjective.bijective_of_nat_card_le
  exact h.2.trans CFSG.Sporadic.Bridge.M12.le_card_native

def oldEquivNativeOfBound (h : Finite Old ∧ Nat.card Old ≤ 95040) : Old ≃* Native :=
  MulEquiv.ofBijective toNative (toNative_bijective_of_bound h)

def actualEquivOldOfBound (h : Finite Old ∧ Nat.card Old ≤ 95040) :
    TauCeti.SporadicName.M12.Group ≃* Old :=
  (Classical.choice CFSG.Sporadic.Bridge.M12.nonempty_mulEquiv).symm.trans
    (oldEquivNativeOfBound h).symm

end SymmetricSubgroupAsymptotics.M12ActualNativeOldMap
