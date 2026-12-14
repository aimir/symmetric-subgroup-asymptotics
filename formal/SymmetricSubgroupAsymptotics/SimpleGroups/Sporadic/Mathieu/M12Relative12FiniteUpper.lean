import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M12Relative12SelectedReplay
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M12M11SelectedAbstractHom
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.M11OldPresentationCompleteCover
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.FinitePresentationImageSubgroupCover

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.M12Relative12FiniteUpper
open FinitePresentationCosetLink
open M12M11SelectedAbstractHom (hom imageU imageV)
abbrev G := CFSG.Models.Presentations.M12.Model
abbrev A := CFSG.Models.Presentations.M11.Model
abbrev generators := M12M11AbstractRewrite.generators
def subgroupGenerators : Fin 2 → hom.range := ![imageU,imageV]
private theorem eval_singleton {B : Type*} [Group B] (f : Fin 2 → B) (i : Fin 2) :
    eval f [(i,true)] = f i := by
  change FreeGroup.lift f (FreeGroup.of i) = f i
  exact FreeGroup.lift_apply_of
private theorem seed0 : eval generators [(0,true)] =
    (eval (G := hom.range) subgroupGenerators [(0,true)] : G) := by
  rw [eval_singleton,eval_singleton]
  rfl
private theorem seed1 : eval generators
    [(0,true),(1,false),(0,true),(1,true),(0,true),(1,true),(0,true),(1,false),
     (0,true),(1,false),(0,true),(1,true),(0,true),(1,false),(0,true),(1,true)] =
    (eval (G := hom.range) subgroupGenerators [(1,true)] : G) := by
  rw [eval_singleton]
  change eval generators _ = M12M11SelectedAbstractWords.v
  have hfree : FreeGroup.mk
      [(0,true),(1,false),(0,true),(1,true),(0,true),(1,true),(0,true),(1,false),
       (0,true),(1,false),(0,true),(1,true),(0,true),(1,false),(0,true),(1,true)] =
      FreeGroup.of (0 : Fin 2) * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
      FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
      FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 := by decide +kernel
  unfold eval
  rw [hfree]
  simp only [map_mul,map_inv,FreeGroup.lift_apply_of,M12M11AbstractRewrite.generators,
    M12M11SelectedAbstractWords.v,M12M11SelectedAbstractWords.x,M12M11SelectedAbstractWords.y]

def positive := M12Relative12SelectedReplay.positive hom.range generators subgroupGenerators seed0 seed1
  (by simpa only [eval_nil] using M12M11AbstractRewrite.relation0)
  (by simpa only [eval_nil] using M12M11AbstractRewrite.relation1)
  (by simpa only [eval_nil] using M12M11AbstractRewrite.relation2)
  (by simpa only [eval_nil] using M12M11AbstractRewrite.relation3)
  (by simpa only [eval_nil] using M12M11AbstractRewrite.relation4)
  (by simpa only [eval_nil] using M12M11AbstractRewrite.relation5)

theorem complete : FinitePresentationCompleteCosetCover.Certificate hom.range generators
    M12Relative12SelectedReplay.reps := FinitePresentationPositiveCosetCover.toCertificate hom.range generators
  M12Relative12SelectedReplay.reps positive

private theorem eval_surjective : Function.Surjective (eval generators) := by
  intro z
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective
    {w | w ∈ CFSG.Models.Presentations.M12.relators} z
  refine Quot.inductionOn w ?_
  intro l
  refine ⟨l,?_⟩
  unfold eval
  have hlift : FreeGroup.lift generators =
      PresentedGroup.mk {w | w ∈ CFSG.Models.Presentations.M12.relators} := by
    apply FreeGroup.ext_hom
    intro i
    rfl
  rw [hlift]
  rfl

theorem finite_card_le : Finite G ∧ Nat.card G ≤ 95040 := by
  have hA := M11OldCosetCover.finite_card_le
  haveI : Finite A := hA.1
  obtain ⟨hfinite,hcard⟩ := FinitePresentationImageSubgroupCover.finite_and_card_le
    hom generators M12Relative12SelectedReplay.reps complete eval_surjective
  refine ⟨hfinite,?_⟩
  exact hcard.trans (by simpa only [show 7920*12=95040 by decide] using
    Nat.mul_le_mul_right 12 hA.2)
end SymmetricSubgroupAsymptotics.M12Relative12FiniteUpper
