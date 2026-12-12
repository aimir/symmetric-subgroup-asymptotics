module
import all Mathlib.GroupTheory.PresentedGroup
import all Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.Presentation.GroupPresentation
import all TauCeti.GroupTheory.Presentation.Relator
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.One
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.One

public section
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.JankoOneOriginalLiteralRowFacet
open TauCeti

@[expose] def commWord {G : Type*} [Group G] (a b : G) : G := a⁻¹ * b⁻¹ * a * b
@[expose] def conjugateWord {G : Type*} [Group G] (a b : G) : G := b⁻¹ * a * b

/-- Explicit reindexing of finite generator types; no private definition is unfolded
in a public declaration's type. -/
@[expose] def castGeneratorEquiv {m n : ℕ} (h : m = n) : Fin m ≃ Fin n where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv i := by apply Fin.ext; rfl
  right_inv i := by apply Fin.ext; rfl

@[simp] theorem castGeneratorEquiv_apply {m n : ℕ} (h : m = n) (i : Fin m) :
    castGeneratorEquiv h i = Fin.cast h i := rfl

@[simp] theorem castGeneratorEquiv_symm_apply {m n : ℕ} (h : m = n) (i : Fin n) :
    (castGeneratorEquiv h).symm i = Fin.cast h.symm i := rfl

@[simp] theorem rename_free_of {m n : ℕ} (h : m = n) (i : Fin m) :
    FreeGroup.freeGroupCongr (castGeneratorEquiv h) (FreeGroup.of i) =
      FreeGroup.of (Fin.cast h i) := FreeGroup.map.of

/-- Equality of relation sets induces the identity on named quotient generators. -/
def quotientEquivOfSetEq {α : Type*} {s t : Set (FreeGroup α)} (h : s = t) :
    PresentedGroup s ≃* PresentedGroup t := by
  subst t
  exact MulEquiv.refl _

@[simp] theorem quotientEquivOfSetEq_apply_of {α : Type*}
    {s t : Set (FreeGroup α)} (h : s = t) (i : α) :
    quotientEquivOfSetEq h (PresentedGroup.of i) = PresentedGroup.of i := by
  subst t
  rfl

/-- Generator renaming followed by literal equality of the relation sets. -/
def quotientEquivOfRenamedSetEq {α β : Type*} (s : Set (FreeGroup α))
    (t : Set (FreeGroup β)) (e : α ≃ β)
    (h : FreeGroup.freeGroupCongr e '' s = t) :
    PresentedGroup s ≃* PresentedGroup t :=
  (PresentedGroup.equivPresentedGroup s e).trans (quotientEquivOfSetEq h)

@[simp] theorem quotientEquivOfRenamedSetEq_apply_of {α β : Type*}
    (s : Set (FreeGroup α)) (t : Set (FreeGroup β)) (e : α ≃ β)
    (h : FreeGroup.freeGroupCongr e '' s = t) (i : α) :
    quotientEquivOfRenamedSetEq s t e h (PresentedGroup.of i) =
      PresentedGroup.of (e i) := by
  change quotientEquivOfSetEq h
    (PresentedGroup.equivPresentedGroup s e (PresentedGroup.of i)) = _
  rw [PresentedGroup.equivPresentedGroup_apply_of, quotientEquivOfSetEq_apply_of]

@[simp] theorem quotientEquivOfRenamedSetEq_symm_apply_of {α β : Type*}
    (s : Set (FreeGroup α)) (t : Set (FreeGroup β)) (e : α ≃ β)
    (h : FreeGroup.freeGroupCongr e '' s = t) (i : β) :
    (quotientEquivOfRenamedSetEq s t e h).symm (PresentedGroup.of i) =
      PresentedGroup.of (e.symm i) := by
  apply (quotientEquivOfRenamedSetEq s t e h).injective
  rw [MulEquiv.apply_symm_apply, quotientEquivOfRenamedSetEq_apply_of,
    Equiv.apply_symm_apply]

/-- Compiling an actual presentation's AST preserves its free-group words. -/
theorem compiled_eq_interpreted (P : GroupPresentation) :
    P.relators.map FreeGroup.mk = P.transcribed.map Relator.toFreeGroup := by
  rw [GroupPresentation.relators_def, List.map_map]
  congr 1
  funext r
  exact Relator.toWord_toFreeGroup r

/-- A list's membership set transports exactly under its generator renaming. -/
theorem image_mem_list {α β : Type*} (f : α → β) (l : List α) :
    f '' {a | a ∈ l} = {b | b ∈ l.map f} := by
  ext b
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]

namespace J1

@[expose] def literalRelators : List (FreeGroup (Fin 2)) :=
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  [
    (x ^ 2),
    (y ^ 3),
    ((x * y) ^ 7),
    (((x * y) * ((((x * y) * x) * ((y⁻¹) ^ 1)) ^ 3)) ^ 5),
    ((((((((x * y) * ((((x * y) * x) * ((y⁻¹) ^ 1)) ^ 6)) * x) * y) * x) * y) * ((x * ((y⁻¹) ^ 1)) ^ 2)) ^ 2)
  ]

abbrev LiteralGroup := PresentedGroup {w : FreeGroup (Fin 2) | w ∈ literalRelators}

/-- Equality of defining relation sets transports their quotients identically. -/
def equivOfRelatorSetEq {α : Type*} {s t : Set (FreeGroup α)} (h : s = t) :
    PresentedGroup s ≃* PresentedGroup t := by
  subst t
  exact MulEquiv.refl _

@[simp] theorem equivOfRelatorSetEq_apply_of {α : Type*}
    {s t : Set (FreeGroup α)} (h : s = t) (i : α) :
    equivOfRelatorSetEq h (PresentedGroup.of i) = PresentedGroup.of i := by
  subst t
  rfl

@[simp] theorem equivOfRelatorSetEq_symm_apply_of {α : Type*}
    {s t : Set (FreeGroup α)} (h : s = t) (i : α) :
    (equivOfRelatorSetEq h).symm (PresentedGroup.of i) = PresentedGroup.of i := by
  subst t
  rfl

/-- Actual upstream generator count, proved without exposing its body in headers. -/
theorem generatorCount_eq : Sporadic.j1Presentation.generatorCount = 2 := by
  rfl

@[expose] def generatorEquiv : Fin Sporadic.j1Presentation.generatorCount ≃ Fin 2 :=
  castGeneratorEquiv generatorCount_eq

/-- The actual interpreted rows, with their generator types explicitly renamed. -/
theorem interpreted_relators_eq_literal :
    (Sporadic.j1Presentation.transcribed.map Relator.toFreeGroup).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  unfold generatorEquiv
  unfold Sporadic.j1Presentation
  change List.map (FreeGroup.freeGroupCongr (Equiv.refl (Fin 2))) _ = _
  simp only [FreeGroup.freeGroupCongr_refl, MulEquiv.refl_apply,
    List.map_cons, List.map_nil,
    Relator.toFreeGroup_pow, Relator.toFreeGroup_commInvInv,
    Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen,
    literalRelators, commWord, conjugateWord, pow_one, mul_assoc]

/-- Compilation agrees with the same literal rows after the same renaming. -/
theorem compiled_relators_eq_literal :
    (Sporadic.j1Presentation.relators.map FreeGroup.mk).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  rw [compiled_eq_interpreted]
  exact interpreted_relators_eq_literal

/-- The full actual relation set is transported, not a selected subset. -/
theorem relatorSet_eq_literal :
    FreeGroup.freeGroupCongr generatorEquiv '' Sporadic.j1Presentation.relatorSet =
      {w | w ∈ literalRelators} := by
  change FreeGroup.freeGroupCongr generatorEquiv ''
    {w | w ∈ Sporadic.j1Presentation.relators.map FreeGroup.mk} = _
  rw [image_mem_list, compiled_relators_eq_literal]

/-- A genuine presentation equivalence, preserving each explicitly reindexed generator. -/
def literalEquivTauCeti : LiteralGroup ≃* GroupPresentation.Group Sporadic.j1Presentation :=
  (quotientEquivOfRenamedSetEq Sporadic.j1Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal).symm

@[simp] theorem literalEquivTauCeti_apply_of (i : Fin 2) :
    literalEquivTauCeti (PresentedGroup.of i) =
      PresentedGroup.of (rels := Sporadic.j1Presentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i) := by
  exact quotientEquivOfRenamedSetEq_symm_apply_of _ _ _ _ i

@[simp] theorem literalEquivTauCeti_symm_apply_of (i : Fin 2) :
    literalEquivTauCeti.symm
      (PresentedGroup.of (rels := Sporadic.j1Presentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i)) = PresentedGroup.of i := by
  change (quotientEquivOfRenamedSetEq Sporadic.j1Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal)
    (PresentedGroup.of (generatorEquiv.symm i)) = PresentedGroup.of i
  have h := quotientEquivOfRenamedSetEq_apply_of Sporadic.j1Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal
    (generatorEquiv.symm i)
  simpa only [Equiv.apply_symm_apply] using h

end J1

end SymmetricSubgroupAsymptotics.JankoOneOriginalLiteralRowFacet
