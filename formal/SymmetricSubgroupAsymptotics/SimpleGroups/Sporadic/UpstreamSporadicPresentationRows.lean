/-
Source-only module-boundary adapter. Literal relation data are retained from
this project's pinned ATLAS imports; actual row semantics are proved from
TauCeti6e0c6acab5f4c6f42e5f5bab9bd5e4e84f74c380. TauCeti contributor source
is Apache2.0. No old SSA module or reconstructed TauCeti Core is imported.
-/
module

import all Mathlib.GroupTheory.PresentedGroup
import all Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.Presentation.GroupPresentation
import all TauCeti.GroupTheory.Presentation.Relator
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.One
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.One
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.Three
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.Three
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.Four
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.Four
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.HigmanSims
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.HigmanSims
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.McLaughlin
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.McLaughlin
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Held
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Held
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.Two
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.Two

public section
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.UpstreamSporadicPresentationRows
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

namespace J3

@[expose] def literalRelators : List (FreeGroup (Fin 2)) :=
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  [
    (x ^ 2),
    (y ^ 3),
    ((commWord x y) ^ 9),
    ((x * y) ^ 19),
    ((((x * y) ^ 6) * ((x * ((y⁻¹) ^ 1)) ^ 5)) ^ 2),
    (((((((((((((((((x * y) * x) * y) * x) * ((y⁻¹) ^ 1)) ^ 2) * x) * y) * x) * ((y⁻¹) ^ 1)) * x) * ((y⁻¹) ^ 1)) * x) * y) * x) * ((y⁻¹) ^ 1)) ^ 2),
    ((((((((((((x * y) * x) * y) * ((((x * y) * x) * ((y⁻¹) ^ 1)) ^ 3)) * x) * y) * x) * y) * ((((x * y) * x) * ((y⁻¹) ^ 1)) ^ 4)) * x) * ((y⁻¹) ^ 1)) * ((((x * y) * x) * ((y⁻¹) ^ 1)) ^ 3)),
    ((((x * y) ^ 3) * ((((x * y) * x) * ((y⁻¹) ^ 1)) ^ 2)) ^ 4)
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
theorem generatorCount_eq : Sporadic.j3Presentation.generatorCount = 2 := by
  rfl

@[expose] def generatorEquiv : Fin Sporadic.j3Presentation.generatorCount ≃ Fin 2 :=
  castGeneratorEquiv generatorCount_eq

/-- The actual interpreted rows, with their generator types explicitly renamed. -/
theorem interpreted_relators_eq_literal :
    (Sporadic.j3Presentation.transcribed.map Relator.toFreeGroup).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  unfold generatorEquiv
  unfold Sporadic.j3Presentation
  change List.map (FreeGroup.freeGroupCongr (Equiv.refl (Fin 2))) _ = _
  simp only [FreeGroup.freeGroupCongr_refl, MulEquiv.refl_apply,
    List.map_cons, List.map_nil,
    Relator.toFreeGroup_pow, Relator.toFreeGroup_commInvInv,
    Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen,
    literalRelators, commWord, conjugateWord, pow_one, mul_assoc]

/-- Compilation agrees with the same literal rows after the same renaming. -/
theorem compiled_relators_eq_literal :
    (Sporadic.j3Presentation.relators.map FreeGroup.mk).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  rw [compiled_eq_interpreted]
  exact interpreted_relators_eq_literal

/-- The full actual relation set is transported, not a selected subset. -/
theorem relatorSet_eq_literal :
    FreeGroup.freeGroupCongr generatorEquiv '' Sporadic.j3Presentation.relatorSet =
      {w | w ∈ literalRelators} := by
  change FreeGroup.freeGroupCongr generatorEquiv ''
    {w | w ∈ Sporadic.j3Presentation.relators.map FreeGroup.mk} = _
  rw [image_mem_list, compiled_relators_eq_literal]

/-- A genuine presentation equivalence, preserving each explicitly reindexed generator. -/
def literalEquivTauCeti : LiteralGroup ≃* GroupPresentation.Group Sporadic.j3Presentation :=
  (quotientEquivOfRenamedSetEq Sporadic.j3Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal).symm

@[simp] theorem literalEquivTauCeti_apply_of (i : Fin 2) :
    literalEquivTauCeti (PresentedGroup.of i) =
      PresentedGroup.of (rels := Sporadic.j3Presentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i) := by
  exact quotientEquivOfRenamedSetEq_symm_apply_of _ _ _ _ i

@[simp] theorem literalEquivTauCeti_symm_apply_of (i : Fin 2) :
    literalEquivTauCeti.symm
      (PresentedGroup.of (rels := Sporadic.j3Presentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i)) = PresentedGroup.of i := by
  change (quotientEquivOfRenamedSetEq Sporadic.j3Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal)
    (PresentedGroup.of (generatorEquiv.symm i)) = PresentedGroup.of i
  have h := quotientEquivOfRenamedSetEq_apply_of Sporadic.j3Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal
    (generatorEquiv.symm i)
  simpa only [Equiv.apply_symm_apply] using h

end J3

namespace J4

@[expose] def literalRelators : List (FreeGroup (Fin 3)) :=
  let x : FreeGroup (Fin 3) := FreeGroup.of 0
  let y : FreeGroup (Fin 3) := FreeGroup.of 1
  let t : FreeGroup (Fin 3) := FreeGroup.of 2
  [
    (x ^ 2),
    (y ^ 3),
    ((x * y) ^ 23),
    ((commWord x y) ^ 12),
    ((commWord x ((y * x) * y)) ^ 5),
    (((((((x * y) * x) * y) * x) * ((y⁻¹) ^ 1)) ^ 3) * ((((((x * y) * x) * ((y⁻¹) ^ 1)) * x) * ((y⁻¹) ^ 1)) ^ 3)),
    (((x * y) * ((((x * y) * x) * ((y⁻¹) ^ 1)) ^ 3)) ^ 4),
    (t ^ 2),
    (commWord t x),
    (commWord t ((((y * x) * y) * ((x * ((y⁻¹) ^ 1)) ^ 2)) * ((x * y) ^ 3))),
    ((y * (conjugateWord t (((((((y * x) * ((y⁻¹) ^ 1)) * x) * y) * x) * ((y⁻¹) ^ 1)) * x))) ^ 3),
    ((((((((((y * x) * y) * x) * y) * x) * y) ^ 3) * t) * (conjugateWord t (((((x * y) ^ 3) * y) * ((x * y) ^ 6)) * y))) ^ 2)
  ]

abbrev LiteralGroup := PresentedGroup {w : FreeGroup (Fin 3) | w ∈ literalRelators}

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
theorem generatorCount_eq : Sporadic.j4Presentation.generatorCount = 3 := by
  rfl

@[expose] def generatorEquiv : Fin Sporadic.j4Presentation.generatorCount ≃ Fin 3 :=
  castGeneratorEquiv generatorCount_eq

/-- The actual interpreted rows, with their generator types explicitly renamed. -/
theorem interpreted_relators_eq_literal :
    (Sporadic.j4Presentation.transcribed.map Relator.toFreeGroup).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  unfold generatorEquiv
  unfold Sporadic.j4Presentation
  change List.map (FreeGroup.freeGroupCongr (Equiv.refl (Fin 3))) _ = _
  simp only [FreeGroup.freeGroupCongr_refl, MulEquiv.refl_apply,
    List.map_cons, List.map_nil,
    Relator.toFreeGroup_pow, Relator.toFreeGroup_commInvInv,
    Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen,
    literalRelators, commWord, conjugateWord, pow_one, mul_assoc]

/-- Compilation agrees with the same literal rows after the same renaming. -/
theorem compiled_relators_eq_literal :
    (Sporadic.j4Presentation.relators.map FreeGroup.mk).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  rw [compiled_eq_interpreted]
  exact interpreted_relators_eq_literal

/-- The full actual relation set is transported, not a selected subset. -/
theorem relatorSet_eq_literal :
    FreeGroup.freeGroupCongr generatorEquiv '' Sporadic.j4Presentation.relatorSet =
      {w | w ∈ literalRelators} := by
  change FreeGroup.freeGroupCongr generatorEquiv ''
    {w | w ∈ Sporadic.j4Presentation.relators.map FreeGroup.mk} = _
  rw [image_mem_list, compiled_relators_eq_literal]

/-- A genuine presentation equivalence, preserving each explicitly reindexed generator. -/
def literalEquivTauCeti : LiteralGroup ≃* GroupPresentation.Group Sporadic.j4Presentation :=
  (quotientEquivOfRenamedSetEq Sporadic.j4Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal).symm

@[simp] theorem literalEquivTauCeti_apply_of (i : Fin 3) :
    literalEquivTauCeti (PresentedGroup.of i) =
      PresentedGroup.of (rels := Sporadic.j4Presentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i) := by
  exact quotientEquivOfRenamedSetEq_symm_apply_of _ _ _ _ i

@[simp] theorem literalEquivTauCeti_symm_apply_of (i : Fin 3) :
    literalEquivTauCeti.symm
      (PresentedGroup.of (rels := Sporadic.j4Presentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i)) = PresentedGroup.of i := by
  change (quotientEquivOfRenamedSetEq Sporadic.j4Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal)
    (PresentedGroup.of (generatorEquiv.symm i)) = PresentedGroup.of i
  have h := quotientEquivOfRenamedSetEq_apply_of Sporadic.j4Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal
    (generatorEquiv.symm i)
  simpa only [Equiv.apply_symm_apply] using h

end J4

namespace HS

@[expose] def literalRelators : List (FreeGroup (Fin 2)) :=
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  [
    (x ^ 2),
    (y ^ 5),
    ((x * y) ^ 11),
    ((x * (y ^ 2)) ^ 10),
    ((commWord x y) ^ 5),
    ((commWord x ((y * x) * y)) ^ 3),
    ((commWord x (y ^ 2)) ^ 6),
    ((((((((((((((((((x * y) * x) * y) * x) * (y ^ 2)) * x) * ((y⁻¹) ^ 1)) * x) * ((y⁻¹) ^ 2)) * x) * ((y⁻¹) ^ 1)) * x) * (y ^ 2)) * x) * y) * x) * y) * ((x * ((y⁻¹) ^ 2)) ^ 4)),
    (((((((((x * y) * (((x * (y ^ 2)) * ((x * ((y⁻¹) ^ 2)) ^ 2)) ^ 2)) * x) * (y ^ 2)) * x) * y) * x) * (y ^ 2)) * ((((x * ((y⁻¹) ^ 1)) * x) * (y ^ 2)) ^ 2)),
    ((((((((((((((((((((x * y) * x) * y) * ((x * (y ^ 2)) ^ 2)) * x) * y) * ((x * ((y⁻¹) ^ 1)) ^ 2)) * x) * y) * ((x * (y ^ 2)) ^ 2)) * x) * y) * x) * y) * x) * ((y⁻¹) ^ 2)) * x) * ((y⁻¹) ^ 1)) * x) * ((y⁻¹) ^ 2)),
    ((((((((((((((((x * y) * x) * y) * x) * (y ^ 2)) * x) * ((y⁻¹) ^ 1)) * x) * ((y⁻¹) ^ 2)) * x) * y) * x) * y) * x) * ((y⁻¹) ^ 1)) ^ 2),
    (((((((((((((((((((((((x * y) * x) * y) * x) * (y ^ 2)) ^ 2) * x) * y) * x) * y) * x) * ((y⁻¹) ^ 1)) * x) * y) * x) * y) * ((x * (y ^ 2)) ^ 3)) * x) * y) * x) * y) * x) * ((y⁻¹) ^ 1)),
    ((((((((((((((((((((x * y) * ((((x * y) * x) * (y ^ 2)) ^ 3)) * x) * y) * x) * y) * x) * (y ^ 2)) * x) * ((y⁻¹) ^ 1)) * x) * y) * x) * ((y⁻¹) ^ 2)) * x) * y) * x) * ((y⁻¹) ^ 1)) * x) * (y ^ 2))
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
theorem generatorCount_eq : Sporadic.hsPresentation.generatorCount = 2 := by
  rfl

@[expose] def generatorEquiv : Fin Sporadic.hsPresentation.generatorCount ≃ Fin 2 :=
  castGeneratorEquiv generatorCount_eq

/-- The actual interpreted rows, with their generator types explicitly renamed. -/
theorem interpreted_relators_eq_literal :
    (Sporadic.hsPresentation.transcribed.map Relator.toFreeGroup).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  unfold generatorEquiv
  unfold Sporadic.hsPresentation
  change List.map (FreeGroup.freeGroupCongr (Equiv.refl (Fin 2))) _ = _
  simp only [FreeGroup.freeGroupCongr_refl, MulEquiv.refl_apply,
    List.map_cons, List.map_nil,
    Relator.toFreeGroup_pow, Relator.toFreeGroup_commInvInv,
    Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen,
    literalRelators, commWord, conjugateWord, pow_one, mul_assoc]

/-- Compilation agrees with the same literal rows after the same renaming. -/
theorem compiled_relators_eq_literal :
    (Sporadic.hsPresentation.relators.map FreeGroup.mk).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  rw [compiled_eq_interpreted]
  exact interpreted_relators_eq_literal

/-- The full actual relation set is transported, not a selected subset. -/
theorem relatorSet_eq_literal :
    FreeGroup.freeGroupCongr generatorEquiv '' Sporadic.hsPresentation.relatorSet =
      {w | w ∈ literalRelators} := by
  change FreeGroup.freeGroupCongr generatorEquiv ''
    {w | w ∈ Sporadic.hsPresentation.relators.map FreeGroup.mk} = _
  rw [image_mem_list, compiled_relators_eq_literal]

/-- A genuine presentation equivalence, preserving each explicitly reindexed generator. -/
def literalEquivTauCeti : LiteralGroup ≃* GroupPresentation.Group Sporadic.hsPresentation :=
  (quotientEquivOfRenamedSetEq Sporadic.hsPresentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal).symm

@[simp] theorem literalEquivTauCeti_apply_of (i : Fin 2) :
    literalEquivTauCeti (PresentedGroup.of i) =
      PresentedGroup.of (rels := Sporadic.hsPresentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i) := by
  exact quotientEquivOfRenamedSetEq_symm_apply_of _ _ _ _ i

@[simp] theorem literalEquivTauCeti_symm_apply_of (i : Fin 2) :
    literalEquivTauCeti.symm
      (PresentedGroup.of (rels := Sporadic.hsPresentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i)) = PresentedGroup.of i := by
  change (quotientEquivOfRenamedSetEq Sporadic.hsPresentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal)
    (PresentedGroup.of (generatorEquiv.symm i)) = PresentedGroup.of i
  have h := quotientEquivOfRenamedSetEq_apply_of Sporadic.hsPresentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal
    (generatorEquiv.symm i)
  simpa only [Equiv.apply_symm_apply] using h

end HS

namespace McL

@[expose] def literalRelators : List (FreeGroup (Fin 2)) :=
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  [
    (x ^ 2),
    (y ^ 5),
    ((commWord x y) ^ 5),
    ((x * y) ^ 11),
    ((x * (y ^ 2)) ^ 12),
    ((commWord x (y ^ 2)) ^ 6),
    ((((x * y) * x) * ((y⁻¹) ^ 2)) ^ 7),
    ((commWord x ((((((((y⁻¹) ^ 2) * x) * y) * x) * y) * x) * (y ^ 2))) ^ 2),
    (commWord x (((((((((((((y⁻¹) ^ 2) * x) * (y ^ 2)) * x) * ((y⁻¹) ^ 1)) * x) * y) * ((x * (y ^ 2)) ^ 2)) * x) * y) * x) * ((y⁻¹) ^ 1))),
    ((commWord x (y * ((x * (y ^ 2)) ^ 3))) ^ 2),
    ((commWord x ((((y ^ 2) * x) * y) * ((x * (y ^ 2)) ^ 2))) ^ 2),
    (((((((((((((x * y) * x) * (y ^ 2)) * x) * ((y⁻¹) ^ 2)) * x) * y) * x) * ((y⁻¹) ^ 1)) * x) * (y ^ 2)) * ((((x * ((y⁻¹) ^ 2)) * x) * y) ^ 2)) * ((((((x * (y ^ 2)) * x) * ((y⁻¹) ^ 2)) * x) * (y ^ 2)) ^ 2)),
    ((commWord x (((((((y ^ 2) * x) * (y ^ 2)) * x) * ((y⁻¹) ^ 1)) * x) * (y ^ 2))) ^ 2),
    ((commWord x (((y ^ 2) * x) * y)) ^ 4),
    ((commWord x (((y ^ 2) * x) * (y ^ 2))) ^ 4)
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
theorem generatorCount_eq : Sporadic.mclPresentation.generatorCount = 2 := by
  rfl

@[expose] def generatorEquiv : Fin Sporadic.mclPresentation.generatorCount ≃ Fin 2 :=
  castGeneratorEquiv generatorCount_eq

/-- The actual interpreted rows, with their generator types explicitly renamed. -/
theorem interpreted_relators_eq_literal :
    (Sporadic.mclPresentation.transcribed.map Relator.toFreeGroup).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  unfold generatorEquiv
  unfold Sporadic.mclPresentation
  change List.map (FreeGroup.freeGroupCongr (Equiv.refl (Fin 2))) _ = _
  simp only [FreeGroup.freeGroupCongr_refl, MulEquiv.refl_apply,
    List.map_cons, List.map_nil,
    Relator.toFreeGroup_pow, Relator.toFreeGroup_commInvInv,
    Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen,
    literalRelators, commWord, conjugateWord, pow_one, mul_assoc]

/-- Compilation agrees with the same literal rows after the same renaming. -/
theorem compiled_relators_eq_literal :
    (Sporadic.mclPresentation.relators.map FreeGroup.mk).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  rw [compiled_eq_interpreted]
  exact interpreted_relators_eq_literal

/-- The full actual relation set is transported, not a selected subset. -/
theorem relatorSet_eq_literal :
    FreeGroup.freeGroupCongr generatorEquiv '' Sporadic.mclPresentation.relatorSet =
      {w | w ∈ literalRelators} := by
  change FreeGroup.freeGroupCongr generatorEquiv ''
    {w | w ∈ Sporadic.mclPresentation.relators.map FreeGroup.mk} = _
  rw [image_mem_list, compiled_relators_eq_literal]

/-- A genuine presentation equivalence, preserving each explicitly reindexed generator. -/
def literalEquivTauCeti : LiteralGroup ≃* GroupPresentation.Group Sporadic.mclPresentation :=
  (quotientEquivOfRenamedSetEq Sporadic.mclPresentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal).symm

@[simp] theorem literalEquivTauCeti_apply_of (i : Fin 2) :
    literalEquivTauCeti (PresentedGroup.of i) =
      PresentedGroup.of (rels := Sporadic.mclPresentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i) := by
  exact quotientEquivOfRenamedSetEq_symm_apply_of _ _ _ _ i

@[simp] theorem literalEquivTauCeti_symm_apply_of (i : Fin 2) :
    literalEquivTauCeti.symm
      (PresentedGroup.of (rels := Sporadic.mclPresentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i)) = PresentedGroup.of i := by
  change (quotientEquivOfRenamedSetEq Sporadic.mclPresentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal)
    (PresentedGroup.of (generatorEquiv.symm i)) = PresentedGroup.of i
  have h := quotientEquivOfRenamedSetEq_apply_of Sporadic.mclPresentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal
    (generatorEquiv.symm i)
  simpa only [Equiv.apply_symm_apply] using h

end McL

namespace He

@[expose] def literalRelators : List (FreeGroup (Fin 2)) :=
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  [
    (x ^ 2),
    (y ^ 7),
    ((x * y) ^ 17),
    (commWord x ((((((((y * x) * y) * x) * ((y⁻¹) ^ 1)) * x) * y) * x) * y)),
    ((commWord x (y ^ 3)) ^ 5),
    ((commWord x y) ^ 6),
    ((((((((((((((((((x * y) ^ 4) * x) * (y ^ 2)) * x) * ((y⁻¹) ^ 3)) * x) * y) * x) * y) * x) * ((y⁻¹) ^ 1)) * x) * (y ^ 3)) * x) * ((y⁻¹) ^ 2)) * x) * (y ^ 2))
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
theorem generatorCount_eq : Sporadic.hePresentation.generatorCount = 2 := by
  rfl

@[expose] def generatorEquiv : Fin Sporadic.hePresentation.generatorCount ≃ Fin 2 :=
  castGeneratorEquiv generatorCount_eq

/-- Source positions four and six exchange places; the full renamed sets agree. -/
theorem interpreted_relatorSet_eq_literal :
    {w | w ∈ (Sporadic.hePresentation.transcribed.map Relator.toFreeGroup).map
      (FreeGroup.freeGroupCongr generatorEquiv)} =
      {w | w ∈ literalRelators} := by
  have hp : ((Sporadic.hePresentation.transcribed.map Relator.toFreeGroup).map
      (FreeGroup.freeGroupCongr generatorEquiv)).Perm literalRelators := by
    unfold generatorEquiv
    unfold Sporadic.hePresentation
    change (List.map (FreeGroup.freeGroupCongr (Equiv.refl (Fin 2))) _).Perm _
    simp only [FreeGroup.freeGroupCongr_refl, MulEquiv.refl_apply,
      List.map_cons, List.map_nil,
    Relator.toFreeGroup_pow, Relator.toFreeGroup_commInvInv,
    Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen,
    literalRelators, commWord, conjugateWord, pow_one, mul_assoc]
    apply List.Perm.cons
    apply List.Perm.cons
    apply List.Perm.cons
    exact (List.Perm.swap _ _ _).trans
      ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
  ext w
  exact hp.mem_iff

/-- Compilation and reindexing preserve the whole actual relation set. -/
theorem relatorSet_eq_literal :
    FreeGroup.freeGroupCongr generatorEquiv '' Sporadic.hePresentation.relatorSet =
      {w | w ∈ literalRelators} := by
  change FreeGroup.freeGroupCongr generatorEquiv ''
    {w | w ∈ Sporadic.hePresentation.relators.map FreeGroup.mk} = _
  rw [image_mem_list, compiled_eq_interpreted]
  exact interpreted_relatorSet_eq_literal

/-- A genuine presentation equivalence, preserving each explicitly reindexed generator. -/
def literalEquivTauCeti : LiteralGroup ≃* GroupPresentation.Group Sporadic.hePresentation :=
  (quotientEquivOfRenamedSetEq Sporadic.hePresentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal).symm

@[simp] theorem literalEquivTauCeti_apply_of (i : Fin 2) :
    literalEquivTauCeti (PresentedGroup.of i) =
      PresentedGroup.of (rels := Sporadic.hePresentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i) := by
  exact quotientEquivOfRenamedSetEq_symm_apply_of _ _ _ _ i

@[simp] theorem literalEquivTauCeti_symm_apply_of (i : Fin 2) :
    literalEquivTauCeti.symm
      (PresentedGroup.of (rels := Sporadic.hePresentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i)) = PresentedGroup.of i := by
  change (quotientEquivOfRenamedSetEq Sporadic.hePresentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal)
    (PresentedGroup.of (generatorEquiv.symm i)) = PresentedGroup.of i
  have h := quotientEquivOfRenamedSetEq_apply_of Sporadic.hePresentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal
    (generatorEquiv.symm i)
  simpa only [Equiv.apply_symm_apply] using h

end He

namespace Co2

@[expose] def literalRelators : List (FreeGroup (Fin 2)) :=
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  [
    (x ^ 2),
    (y ^ 5),
    ((x * (y ^ 2)) ^ 9),
    ((commWord x y) ^ 4),
    ((commWord x (y ^ 2)) ^ 4),
    ((commWord x ((y * x) * y)) ^ 3),
    ((commWord x ((((y * x) * (y ^ 2)) * x) * y)) ^ 2),
    ((commWord x ((y * x) * ((y⁻¹) ^ 2))) ^ 3),
    ((commWord x ((((((y⁻¹) ^ 2) * x) * y) * x) * ((y⁻¹) ^ 2))) ^ 2),
    ((((((((x * y) * x) * (y ^ 2)) * x) * ((y⁻¹) ^ 1)) * x) * ((y⁻¹) ^ 2)) ^ 7)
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
theorem generatorCount_eq : Sporadic.co2Presentation.generatorCount = 2 := by
  rfl

@[expose] def generatorEquiv : Fin Sporadic.co2Presentation.generatorCount ≃ Fin 2 :=
  castGeneratorEquiv generatorCount_eq

/-- The actual interpreted rows, with their generator types explicitly renamed. -/
theorem interpreted_relators_eq_literal :
    (Sporadic.co2Presentation.transcribed.map Relator.toFreeGroup).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  unfold generatorEquiv
  unfold Sporadic.co2Presentation
  change List.map (FreeGroup.freeGroupCongr (Equiv.refl (Fin 2))) _ = _
  simp only [FreeGroup.freeGroupCongr_refl, MulEquiv.refl_apply,
    List.map_cons, List.map_nil,
    Relator.toFreeGroup_pow, Relator.toFreeGroup_commInvInv,
    Relator.toFreeGroup_mul, Relator.toFreeGroup_inv, Relator.toFreeGroup_gen,
    literalRelators, commWord, conjugateWord, pow_one, mul_assoc]

/-- Compilation agrees with the same literal rows after the same renaming. -/
theorem compiled_relators_eq_literal :
    (Sporadic.co2Presentation.relators.map FreeGroup.mk).map
      (FreeGroup.freeGroupCongr generatorEquiv) = literalRelators := by
  rw [compiled_eq_interpreted]
  exact interpreted_relators_eq_literal

/-- The full actual relation set is transported, not a selected subset. -/
theorem relatorSet_eq_literal :
    FreeGroup.freeGroupCongr generatorEquiv '' Sporadic.co2Presentation.relatorSet =
      {w | w ∈ literalRelators} := by
  change FreeGroup.freeGroupCongr generatorEquiv ''
    {w | w ∈ Sporadic.co2Presentation.relators.map FreeGroup.mk} = _
  rw [image_mem_list, compiled_relators_eq_literal]

/-- A genuine presentation equivalence, preserving each explicitly reindexed generator. -/
def literalEquivTauCeti : LiteralGroup ≃* GroupPresentation.Group Sporadic.co2Presentation :=
  (quotientEquivOfRenamedSetEq Sporadic.co2Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal).symm

@[simp] theorem literalEquivTauCeti_apply_of (i : Fin 2) :
    literalEquivTauCeti (PresentedGroup.of i) =
      PresentedGroup.of (rels := Sporadic.co2Presentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i) := by
  exact quotientEquivOfRenamedSetEq_symm_apply_of _ _ _ _ i

@[simp] theorem literalEquivTauCeti_symm_apply_of (i : Fin 2) :
    literalEquivTauCeti.symm
      (PresentedGroup.of (rels := Sporadic.co2Presentation.relatorSet)
        (Fin.cast generatorCount_eq.symm i)) = PresentedGroup.of i := by
  change (quotientEquivOfRenamedSetEq Sporadic.co2Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal)
    (PresentedGroup.of (generatorEquiv.symm i)) = PresentedGroup.of i
  have h := quotientEquivOfRenamedSetEq_apply_of Sporadic.co2Presentation.relatorSet
    {w | w ∈ literalRelators} generatorEquiv relatorSet_eq_literal
    (generatorEquiv.symm i)
  simpa only [Equiv.apply_symm_apply] using h

end Co2

end SymmetricSubgroupAsymptotics.UpstreamSporadicPresentationRows
