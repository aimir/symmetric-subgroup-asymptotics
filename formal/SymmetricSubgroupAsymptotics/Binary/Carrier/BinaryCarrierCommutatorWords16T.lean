module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierDerivedCharacters16T
public import SymmetricSubgroupAsymptotics.Binary.PrimeDerivedCommutatorPairing
section

@[expose] public section

/-! Exact original-generator commutator coefficients. Every group equation
is checked on the sixteen original points. The coefficients apply to all
whole-original-group invariant derived characters through their actual
three-coordinate equivalence. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics.BinaryCarrierCommutatorWords16T1082

open BinaryCarrierDerivedCharacters16T1082

private abbrev g := BinaryActionData16.node1082Generators
private abbrev words := BinaryCarrierDerivedOrder16T1082.basisWords

def commutatorWords (i j : Fin 6) : List (Fin 4) :=
  ![![[],[],[],[0],[1],[]],
    ![[],[],[],[2],[1],[1]],
    ![[],[],[],[0],[0,1,2],[0]],
    ![[0],[2],[0],[],[3],[0,2]],
    ![[1],[1],[0,1,2],[3],[],[2,3]],
    ![[],[1],[0],[0,2],[2,3],[]]] i j

/-- Three-coordinate scalar coefficients, in original generator order. -/
def values (v : Fin 3 → ZMod 2) (i j : Fin 6) : ZMod 2 :=
  ![![0,0,0,v 0,v 1,0],
    ![0,0,0,v 2,v 1,v 1],
    ![0,0,0,v 0,v 0+v 1+v 2,v 0],
    ![v 0,v 2,v 0,0,v 0,v 0+v 2],
    ![v 1,v 1,v 0+v 1+v 2,v 0,0,v 2+v 0],
    ![0,v 1,v 0,v 0+v 2,v 2+v 0,0]] i j

private theorem original_pointwise : ∀ (i j : Fin 6) (x : Fin 16),
    (((commutatorWords i j).map (fun k => (words k).eval g)).prod) x =
      ⁅g i,g j⁆ x := by decide +kernel

theorem original_commutator_word (i j : Fin 6) :
    ((commutatorWords i j).map originalBasis).prod =
      derivedCommutatorElement (closureGenerators g i) (closureGenerators g j) := by
  apply Subtype.ext
  apply Subtype.ext
  let projection : D →* Equiv.Perm (Fin 16) := Original.subtype.comp D.subtype
  change projection (((commutatorWords i j).map originalBasis).prod) = ⁅g i,g j⁆
  have hf : projection ∘ originalBasis = fun k => (words k).eval g := by
    funext k
    exact closureGenerators_eval_coe g (words k)
  rw [map_list_prod, List.map_map, hf]
  exact Equiv.ext (original_pointwise i j)

private theorem character_word (χ : Characters) (w : List (Fin 4)) :
    χ.1 (Additive.ofMul ((w.map originalBasis).prod)) =
      (w.map (fun k => χ.1 (Additive.ofMul (originalBasis k)))).sum := by
  induction w with
  | nil => exact χ.1.map_zero
  | cons k w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change χ.1 (Additive.ofMul (originalBasis k) + Additive.ofMul ((w.map originalBasis).prod)) =
      χ.1 (Additive.ofMul (originalBasis k)) + _
    rw [map_add, ih]

/-- The actual character pairing equals the displayed scalar matrix;
no catalogue or independently chosen matrix is substituted. -/
theorem original_commutator_value (χ : Characters) (i j : Fin 6) :
    derivedCharacterCommutator 2 χ (closureGenerators g i) (closureGenerators g j) =
      values (coordinates χ) i j := by
  change χ.1 (Additive.ofMul (derivedCommutatorElement
    (closureGenerators g i) (closureGenerators g j))) = _
  rw [← original_commutator_word, character_word]
  fin_cases i <;> fin_cases j <;>
    simp [commutatorWords, values, coordinates, fourth_value_eq_first, add_assoc]

end SymmetricSubgroupAsymptotics.BinaryCarrierCommutatorWords16T1082

end
end

end

section

@[expose] public section

/-! Full original-generator commutator values for the literal 16T1083
action. The words reuse the checked original derived-row certificate.
All seven original ambient generators are retained. Scalar values follow
from the actual whole-group invariant character chart, not from a
substituted numerical matrix or a reduced ambient generating family. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics.BinaryCarrierCommutatorWords16T1083

open BinaryCarrierDerivedCharacters16T1083

private abbrev g := BinaryActionData16.node1083Generators
private abbrev words := BinaryCarrierDerivedOrder16T1083.basisWords
abbrev C := BinaryCarrierDerivedOrder16T1083.certificate

/-- The full original commutator row, expressed in the checked derived basis. -/
def commutatorWords (i j : Fin 7) : List (Fin 4) :=
  C.cayley.words (C.commutatorRow i j)

/-- Character values retain the full seven-generator order. The chart
relations remove precisely the actual relative-radical contributions. -/
def values (v : Fin 3 → ZMod 2) (i j : Fin 7) : ZMod 2 :=
  ((commutatorWords i j).map (fun k => ((quotientWords k).map v).sum)).sum

/-- The checked row word is the same original commutator inside D. -/
theorem original_commutator_word (i j : Fin 7) :
    ((commutatorWords i j).map originalBasis).prod =
      derivedCommutatorElement (closureGenerators g i) (closureGenerators g j) := by
  apply Subtype.ext
  change D.subtype (((commutatorWords i j).map originalBasis).prod) =
    ⁅closureGenerators g i, closureGenerators g j⁆
  rw [map_list_prod, List.map_map]
  change ((commutatorWords i j).map (derivedWordGenerators g words)).prod = _
  exact (C.cayley.words_eq (C.commutatorRow i j)).symm.trans (C.commutator_eq i j)

private theorem character_word (χ : Characters) (w : List (Fin 4)) :
    χ.1 (Additive.ofMul ((w.map originalBasis).prod)) =
      (w.map (fun k => χ.1 (Additive.ofMul (originalBasis k)))).sum := by
  induction w with
  | nil => exact χ.1.map_zero
  | cons k w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change χ.1 (Additive.ofMul (originalBasis k) + Additive.ofMul ((w.map originalBasis).prod)) =
      χ.1 (Additive.ofMul (originalBasis k)) + _
    rw [map_add, ih]

/-- Exact character pairing for every pair of the seven original ambient
generators and every whole-original-group invariant derived character. -/
theorem original_commutator_value (χ : Characters) (i j : Fin 7) :
    derivedCharacterCommutator 2 χ (closureGenerators g i) (closureGenerators g j) =
      values (coordinates χ) i j := by
  change χ.1 (Additive.ofMul (derivedCommutatorElement
    (closureGenerators g i) (closureGenerators g j))) = _
  rw [← original_commutator_word, character_word]
  unfold values
  simp only [originalBasis_value]

end SymmetricSubgroupAsymptotics.BinaryCarrierCommutatorWords16T1083

end
end

end

section

@[expose] public section

/-! Full original-generator commutator values for the literal 16T1084
action. The words reuse the checked original derived-row certificate.
All seven original ambient generators are retained. Scalar values follow
from the actual whole-group invariant character chart, not from a
substituted numerical matrix or a reduced ambient generating family. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics.BinaryCarrierCommutatorWords16T1084

open BinaryCarrierDerivedCharacters16T1084

abbrev g := BinaryActionData16.node1084Generators
abbrev words := BinaryCarrierDerivedOrder16T1084.basisWords
abbrev C := BinaryCarrierDerivedOrder16T1084.certificate

/-- The full original commutator row, expressed in the checked derived basis. -/
def commutatorWords (i j : Fin 7) : List (Fin 4) :=
  C.cayley.words (C.commutatorRow i j)

/-- Character values retain the full seven-generator order. The chart
relations remove precisely the actual relative-radical contributions. -/
def values (v : Fin 3 → ZMod 2) (i j : Fin 7) : ZMod 2 :=
  ((commutatorWords i j).map (fun k => ((quotientWords k).map v).sum)).sum

/-- The checked row word is the same original commutator inside D. -/
theorem original_commutator_word (i j : Fin 7) :
    ((commutatorWords i j).map originalBasis).prod =
      derivedCommutatorElement (closureGenerators g i) (closureGenerators g j) := by
  apply Subtype.ext
  change D.subtype (((commutatorWords i j).map originalBasis).prod) =
    ⁅closureGenerators g i, closureGenerators g j⁆
  rw [map_list_prod, List.map_map]
  change ((commutatorWords i j).map (derivedWordGenerators g words)).prod = _
  exact (C.cayley.words_eq (C.commutatorRow i j)).symm.trans (C.commutator_eq i j)

private theorem character_word (χ : Characters) (w : List (Fin 4)) :
    χ.1 (Additive.ofMul ((w.map originalBasis).prod)) =
      (w.map (fun k => χ.1 (Additive.ofMul (originalBasis k)))).sum := by
  induction w with
  | nil => exact χ.1.map_zero
  | cons k w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change χ.1 (Additive.ofMul (originalBasis k) + Additive.ofMul ((w.map originalBasis).prod)) =
      χ.1 (Additive.ofMul (originalBasis k)) + _
    rw [map_add, ih]

/-- Exact character pairing for every pair of the seven original ambient
generators and every whole-original-group invariant derived character. -/
theorem original_commutator_value (χ : Characters) (i j : Fin 7) :
    derivedCharacterCommutator 2 χ (closureGenerators g i) (closureGenerators g j) =
      values (coordinates χ) i j := by
  change χ.1 (Additive.ofMul (derivedCommutatorElement
    (closureGenerators g i) (closureGenerators g j))) = _
  rw [← original_commutator_word, character_word]
  unfold values
  simp only [originalBasis_value]

end SymmetricSubgroupAsymptotics.BinaryCarrierCommutatorWords16T1084

end
end

end

section

@[expose] public section

/-! Literal commutators of the five original 16T1332 generators.
All twenty-five group equations are checked on the original sixteen
points. Their scalar values use the complete whole-group invariant
derived-character chart, even though the derived subgroup is nonabelian.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics.BinaryCarrierCommutatorWords16T1332

open BinaryCarrierDerivedCharacters16T1332

abbrev g := BinaryActionData16.node1332Generators
abbrev words := BinaryCarrierDerivedOrder16T1332.basisWords

def commutatorWords (i j : Fin 5) : List (Fin 6) :=
  ![![[], [], [0], [], [1]],
    ![[], [], [2], [2], [3]],
    ![[0], [2], [], [0], [4]],
    ![[], [2], [0], [], [5]],
    ![[1], [3], [0,2,4], [0,2,5], []]] i j

/-- Four-coordinate values in the literal original-generator order. -/
def values (v : Fin 4 → ZMod 2) (i j : Fin 5) : ZMod 2 :=
  ![![0, 0, 0, 0, v 0],
    ![0, 0, 0, 0, v 1],
    ![0, 0, 0, 0, v 2],
    ![0, 0, 0, 0, v 3],
    ![v 0, v 1, v 2, v 3, 0]] i j

private theorem original_pointwise : ∀ (i j : Fin 5) (x : Fin 16),
    (((commutatorWords i j).map (fun k => (words k).eval g)).prod) x =
      ⁅g i,g j⁆ x := by decide +kernel

theorem original_commutator_word (i j : Fin 5) :
    ((commutatorWords i j).map originalBasis).prod =
      derivedCommutatorElement (closureGenerators g i) (closureGenerators g j) := by
  apply Subtype.ext
  apply Subtype.ext
  let projection : D →* Equiv.Perm (Fin 16) := Original.subtype.comp D.subtype
  change projection (((commutatorWords i j).map originalBasis).prod) = ⁅g i,g j⁆
  have hf : projection ∘ originalBasis = fun k => (words k).eval g := by
    funext k
    exact closureGenerators_eval_coe g (words k)
  rw [map_list_prod, List.map_map, hf]
  exact Equiv.ext (original_pointwise i j)

private theorem character_word (χ : Characters) (w : List (Fin 6)) :
    χ.1 (Additive.ofMul ((w.map originalBasis).prod)) =
      (w.map (fun k => χ.1 (Additive.ofMul (originalBasis k)))).sum := by
  induction w with
  | nil => exact χ.1.map_zero
  | cons k w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change χ.1 (Additive.ofMul (originalBasis k) + Additive.ofMul ((w.map originalBasis).prod)) =
      χ.1 (Additive.ofMul (originalBasis k)) + _
    rw [map_add, ih]

private theorem word_values : ∀ (v : Fin 4 → ZMod 2) (i j : Fin 5),
    ((commutatorWords i j).map
      (fun k => ((quotientWords k).map v).sum)).sum = values v i j := by
  decide +kernel

/-- Every original invariant character has precisely these commutator
values; no extension of the character to Original is assumed. -/
theorem original_commutator_value (χ : Characters) (i j : Fin 5) :
    derivedCharacterCommutator 2 χ (closureGenerators g i) (closureGenerators g j) =
      values (coordinates χ) i j := by
  change χ.1 (Additive.ofMul (derivedCommutatorElement
    (closureGenerators g i) (closureGenerators g j))) = _
  rw [← original_commutator_word, character_word]
  simp_rw [originalBasis_value]
  exact word_values (coordinates χ) i j

end SymmetricSubgroupAsymptotics.BinaryCarrierCommutatorWords16T1332

end
end

end

section

@[expose] public section

/-! Exact original-generator commutator coefficients. Every group equation
is checked on the sixteen original points. The coefficients apply to all
whole-original-group invariant derived characters through their actual
three-coordinate equivalence. The derived subgroup need not be abelian;
all invariant characters retain conjugation by the whole original group. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics.BinaryCarrierCommutatorWords16T1547

open BinaryCarrierDerivedCharacters16T1547

abbrev g := BinaryActionData16.node1547Generators
abbrev words := BinaryCarrierDerivedOrder16T1547.basisWords

def commutatorWords (i j : Fin 6) : List (Fin 5) :=
  ![![[], [], [], [0], [1], [2]],
    ![[], [], [1,1,2], [3], [4], [0,1,2,4,3]],
    ![[], [1,1,2], [], [0,1,1,4], [1,4,3], [0,1,1,4]],
    ![[0], [0,3,0], [0,1,1,4], [], [0,4], []],
    ![[0,1,0], [4], [1,4,3], [0,4], [], [1,0]],
    ![[2], [0,1,2,4,3], [0,1,1,4], [], [1,0], []]] i j

/-- Three-coordinate scalar coefficients, in original generator order. -/
def values (v : Fin 3 → ZMod 2) (i j : Fin 6) : ZMod 2 :=
  ![![0, 0, 0, v 0, v 1, v 2],
    ![0, 0, v 2, v 1, v 0, v 2],
    ![0, v 2, 0, 0, v 0, 0],
    ![v 0, v 1, 0, 0, 0, 0],
    ![v 1, v 0, v 0, 0, 0, v 0+v 1],
    ![v 2, v 2, 0, 0, v 0+v 1, 0]] i j

private theorem original_pointwise : ∀ (i j : Fin 6) (x : Fin 16),
    (((commutatorWords i j).map (fun k => (words k).eval g)).prod) x =
      ⁅g i,g j⁆ x := by decide +kernel

theorem original_commutator_word (i j : Fin 6) :
    ((commutatorWords i j).map originalBasis).prod =
      derivedCommutatorElement (closureGenerators g i) (closureGenerators g j) := by
  apply Subtype.ext
  apply Subtype.ext
  let projection : D →* Equiv.Perm (Fin 16) := Original.subtype.comp D.subtype
  change projection (((commutatorWords i j).map originalBasis).prod) = ⁅g i,g j⁆
  have hf : projection ∘ originalBasis = fun k => (words k).eval g := by
    funext k
    exact closureGenerators_eval_coe g (words k)
  rw [map_list_prod, List.map_map, hf]
  exact Equiv.ext (original_pointwise i j)

private theorem character_word (χ : Characters) (w : List (Fin 5)) :
    χ.1 (Additive.ofMul ((w.map originalBasis).prod)) =
      (w.map (fun k => χ.1 (Additive.ofMul (originalBasis k)))).sum := by
  induction w with
  | nil => exact χ.1.map_zero
  | cons k w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change χ.1 (Additive.ofMul (originalBasis k) + Additive.ofMul ((w.map originalBasis).prod)) =
      χ.1 (Additive.ofMul (originalBasis k)) + _
    rw [map_add, ih]

/-- Scalar reduction of the literal word under the actual character chart. -/
private theorem word_values : ∀ (v : Fin 3 → ZMod 2) (i j : Fin 6),
    ((commutatorWords i j).map
      (fun k => ((quotientWords k).map v).sum)).sum = values v i j := by
  decide +kernel

/-- The actual character pairing equals the displayed scalar matrix;
no catalogue or independently chosen matrix is substituted. -/
theorem original_commutator_value (χ : Characters) (i j : Fin 6) :
    derivedCharacterCommutator 2 χ (closureGenerators g i) (closureGenerators g j) =
      values (coordinates χ) i j := by
  change χ.1 (Additive.ofMul (derivedCommutatorElement
    (closureGenerators g i) (closureGenerators g j))) = _
  rw [← original_commutator_word, character_word]
  simp_rw [originalBasis_value]
  exact word_values (coordinates χ) i j

end SymmetricSubgroupAsymptotics.BinaryCarrierCommutatorWords16T1547

end
end

end
