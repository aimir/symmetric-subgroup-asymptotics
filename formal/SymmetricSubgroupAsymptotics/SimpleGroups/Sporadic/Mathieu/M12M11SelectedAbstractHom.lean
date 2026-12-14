import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M12M11SelectedAbstractWords
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M12M11AbstractRewriteTargets
import SymmetricSubgroupAsymptotics.External.CFSG.Models.Presentations.M11
import Mathlib.Algebra.Group.Subgroup.Ker

/-! SOURCE ONLY pending full raw-word proof gate. All five oldM11 relators
are proved on literal u,v in OLD AtlasM12. No oldM12 finite/simple premise,
no assumed image injectivity, no model recognition. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.M12M11SelectedAbstractHom
open M12M11SelectedAbstractWords (u v)
abbrev Source := CFSG.Models.Presentations.M11.Model
abbrev Target := CFSG.Models.Presentations.M12.Model

theorem relator_zero : u^2=1 := M12M11SelectedAbstractWords.u_square

theorem relator_one :
    v^4=1 := by
  have hfree : FreeGroup.mk [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] =
      ((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)))^4 := by
    decide +kernel
  have h := M12M11AbstractRewrite.target1
  unfold FinitePresentationCosetLink.eval at h
  rw [hfree] at h
  simpa only [map_pow, map_mul, map_inv, FreeGroup.lift_apply_of,
    M12M11AbstractRewrite.generators, M12M11SelectedAbstractWords.u,
    M12M11SelectedAbstractWords.v, M12M11SelectedAbstractWords.x,
    M12M11SelectedAbstractWords.y] using h

theorem relator_two :
    (u*v)^11=1 := by
  have hfree : FreeGroup.mk [(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] =
      ((FreeGroup.of (0 : Fin 2))*((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))))^11 := by
    decide +kernel
  have h := M12M11AbstractRewrite.target2
  unfold FinitePresentationCosetLink.eval at h
  rw [hfree] at h
  simpa only [map_pow, map_mul, map_inv, FreeGroup.lift_apply_of,
    M12M11AbstractRewrite.generators, M12M11SelectedAbstractWords.u,
    M12M11SelectedAbstractWords.v, M12M11SelectedAbstractWords.x,
    M12M11SelectedAbstractWords.y] using h

theorem relator_three :
    (u*v^2)^6=1 := by
  have hfree : FreeGroup.mk [(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] =
      ((FreeGroup.of (0 : Fin 2))*((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)))^2)^6 := by
    decide +kernel
  have h := M12M11AbstractRewrite.target3
  unfold FinitePresentationCosetLink.eval at h
  rw [hfree] at h
  simpa only [map_pow, map_mul, map_inv, FreeGroup.lift_apply_of,
    M12M11AbstractRewrite.generators, M12M11SelectedAbstractWords.u,
    M12M11SelectedAbstractWords.v, M12M11SelectedAbstractWords.x,
    M12M11SelectedAbstractWords.y] using h

theorem relator_four :
    (((((((((((((((((u*v)*u)*v)*u)*((v⁻¹)^1))*u)*v)*u)*(v^2))*u)*((v⁻¹)^1))*u)*v)*u)*((v⁻¹)^1))*u)*((v⁻¹)^1))=1 := by
  have hfree : FreeGroup.mk [(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] =
      ((((((((((((((((((FreeGroup.of (0 : Fin 2))*((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))))*(FreeGroup.of (0 : Fin 2)))*((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))))*(FreeGroup.of (0 : Fin 2)))*((((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)))⁻¹)^1))*(FreeGroup.of (0 : Fin 2)))*((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))))*(FreeGroup.of (0 : Fin 2)))*(((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)))^2))*(FreeGroup.of (0 : Fin 2)))*((((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)))⁻¹)^1))*(FreeGroup.of (0 : Fin 2)))*((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))))*(FreeGroup.of (0 : Fin 2)))*((((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)))⁻¹)^1))*(FreeGroup.of (0 : Fin 2)))*((((FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)) * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of (0 : Fin 2)) * (FreeGroup.of (1 : Fin 2)))⁻¹)^1)) := by
    decide +kernel
  have h := M12M11AbstractRewrite.target4
  unfold FinitePresentationCosetLink.eval at h
  rw [hfree] at h
  simpa only [map_pow, map_mul, map_inv, FreeGroup.lift_apply_of,
    M12M11AbstractRewrite.generators, M12M11SelectedAbstractWords.u,
    M12M11SelectedAbstractWords.v, M12M11SelectedAbstractWords.x,
    M12M11SelectedAbstractWords.y] using h

def generators : Fin 2 → Target := fun i => if i=0 then u else v
@[simp] theorem generators_zero : generators 0=u := rfl
@[simp] theorem generators_one : generators 1=v := rfl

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

def hom : Source →* Target := PresentedGroup.toGroup all_relators
@[simp] theorem hom_zero : hom (PresentedGroup.of (0 : Fin 2))=u := by
  simp [hom, generators]
@[simp] theorem hom_one : hom (PresentedGroup.of (1 : Fin 2))=v := by
  simp [hom, generators]

def image : Subgroup Target := hom.range

theorem u_mem_image : u ∈ image := ⟨PresentedGroup.of (0 : Fin 2), hom_zero⟩
theorem v_mem_image : v ∈ image := ⟨PresentedGroup.of (1 : Fin 2), hom_one⟩

def imageU : image := ⟨u,u_mem_image⟩
def imageV : image := ⟨v,v_mem_image⟩

theorem recover_imageU : hom.rangeRestrict (PresentedGroup.of (0 : Fin 2))=imageU := by
  apply Subtype.ext
  exact hom_zero

theorem recover_imageV : hom.rangeRestrict (PresentedGroup.of (1 : Fin 2))=imageV := by
  apply Subtype.ext
  exact hom_one

theorem onto_image : Function.Surjective hom.rangeRestrict :=
  hom.rangeRestrict_surjective

end SymmetricSubgroupAsymptotics.M12M11SelectedAbstractHom
