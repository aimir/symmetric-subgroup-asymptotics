import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.FinitePresentationCosetLink
import SymmetricSubgroupAsymptotics.External.CFSG.Models.Presentations.M12

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.M12M11AbstractRewrite
open FinitePresentationCosetLink
abbrev G := CFSG.Models.Presentations.M12.Model
def generators (i : Fin 2) : G := PresentedGroup.of i
private theorem lift_generators : FreeGroup.lift generators =
    PresentedGroup.mk {w | w ∈ CFSG.Models.Presentations.M12.relators} := by
  apply FreeGroup.ext_hom
  intro i
  rfl
/-- Equality context transport; this is NOT arbitrary subgroup Link transport. -/
theorem context {u v : Word (Fin 2)} (h : eval generators u = eval generators v)
    (l r : Word (Fin 2)) :
    eval generators ((l ++ u) ++ r) = eval generators ((l ++ v) ++ r) := by
  simpa only [eval_append] using congrArg (fun z => (eval generators l * z) * eval generators r) h
theorem relation0 : eval generators [(0, true),(0, true)] = eval generators [] := by
  rw [eval_nil]
  unfold eval
  rw [lift_generators]
  apply PresentedGroup.one_of_mem
  change FreeGroup.mk [(0, true),(0, true)] ∈ CFSG.Models.Presentations.M12.relators
  decide +kernel
theorem relation1 : eval generators [(1, true),(1, true),(1, true)] = eval generators [] := by
  rw [eval_nil]
  unfold eval
  rw [lift_generators]
  apply PresentedGroup.one_of_mem
  change FreeGroup.mk [(1, true),(1, true),(1, true)] ∈ CFSG.Models.Presentations.M12.relators
  decide +kernel
theorem relation2 : eval generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] = eval generators [] := by
  rw [eval_nil]
  unfold eval
  rw [lift_generators]
  apply PresentedGroup.one_of_mem
  change FreeGroup.mk [(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] ∈ CFSG.Models.Presentations.M12.relators
  decide +kernel
theorem relation3 : eval generators [(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true)] = eval generators [] := by
  rw [eval_nil]
  unfold eval
  rw [lift_generators]
  apply PresentedGroup.one_of_mem
  change FreeGroup.mk [(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true)] ∈ CFSG.Models.Presentations.M12.relators
  decide +kernel
theorem relation4 : eval generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] = eval generators [] := by
  rw [eval_nil]
  unfold eval
  rw [lift_generators]
  apply PresentedGroup.one_of_mem
  change FreeGroup.mk [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] ∈ CFSG.Models.Presentations.M12.relators
  decide +kernel
theorem relation5 : eval generators [(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] = eval generators [] := by
  rw [eval_nil]
  unfold eval
  rw [lift_generators]
  apply PresentedGroup.one_of_mem
  change FreeGroup.mk [(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] ∈ CFSG.Models.Presentations.M12.relators
  decide +kernel

end SymmetricSubgroupAsymptotics.M12M11AbstractRewrite
