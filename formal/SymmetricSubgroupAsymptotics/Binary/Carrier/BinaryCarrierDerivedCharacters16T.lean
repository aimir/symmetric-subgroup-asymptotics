module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierDerivedRadical16T
public import Mathlib.Algebra.CharP.Two
public import SymmetricSubgroupAsymptotics.GroupTheory.PrimeRelativeCharacterCoordinates
section

@[expose] public section

/-! Three literal original derived generators give coordinates on the
whole-original-group invariant character space. The fourth generator has
the same character value as the first because their product is an actual
mixed commutator. Surjectivity follows from the checked exact relative
radical dimension, not from an assumption that characters extend. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerivedCharacters16T1082

abbrev Original := BinaryCarrierDerivedOrder16T1082.Original
abbrev D := commutator Original
abbrev Characters := primeRelativeCharacters 2 D
abbrev g := BinaryActionData16.node1082Generators
abbrev words := BinaryCarrierDerivedOrder16T1082.basisWords
abbrev basis := derivedWordGenerators g words

def originalBasis (j : Fin 4) : D :=
  ⟨basis j, (words j).eval_mem_commutator (closureGenerators g)⟩

theorem originalBasis_full : Subgroup.closure (Set.range originalBasis) = ⊤ := by
  apply Subgroup.map_injective D.subtype_injective
  rw [MonoidHom.map_closure]
  have himage : D.subtype '' Set.range originalBasis = Set.range basis := by
    ext x
    constructor
    · rintro ⟨b, ⟨j, rfl⟩, rfl⟩
      exact Set.mem_range_self j
    · rintro ⟨j, rfl⟩
      exact ⟨originalBasis j, Set.mem_range_self j, rfl⟩
  rw [himage, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact BinaryCarrierDerivedOrder16T1082.certificate.subgroup_eq_commutator

private theorem relation_pointwise : ∀ x : Fin 16,
    ((words 0).eval g * (words 3).eval g) x = ⁅(words 0).eval g, g 4⁆ x := by
  decide +kernel

theorem basis_relation :
    ((originalBasis 0 * originalBasis 3 : D) : Original) =
      ⁅basis 0, closureGenerators g 4⁆ := by
  apply Subtype.ext
  change (basis 0 : Equiv.Perm (Fin 16)) * (basis 3 : Equiv.Perm (Fin 16)) =
    ⁅(basis 0 : Equiv.Perm (Fin 16)), g 4⁆
  have hcoe (j : Fin 4) : (basis j : Equiv.Perm (Fin 16)) = (words j).eval g :=
    closureGenerators_eval_coe g (words j)
  rw [hcoe, hcoe]
  exact Equiv.ext relation_pointwise

theorem fourth_value_eq_first (χ : Characters) :
    χ.1 (Additive.ofMul (originalBasis 3)) = χ.1 (Additive.ofMul (originalBasis 0)) := by
  have hmem : ((originalBasis 0 * originalBasis 3 : D) : Original) ∈
      primeRelativeRadical 2 D := by
    rw [basis_relation]
    exact commutator_mem_primeRelativeRadical 2 D (originalBasis 0) (closureGenerators g 4)
  have hk := (coe_mem_primeRelativeRadical_iff 2 D
    (originalBasis 0 * originalBasis 3)).mp hmem
  have hz := (mem_primeRelativeRadicalKernel_iff 2 D _).mp hk χ
  change χ.1 (Additive.ofMul (originalBasis 0) + Additive.ofMul (originalBasis 3)) = 0 at hz
  rw [map_add] at hz
  have he := eq_neg_of_add_eq_zero_right hz
  simpa only [CharTwo.neg_eq] using he

/-- Literal evaluation on the first three original derived generators. -/
def coordinates : Characters →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun χ i := χ.1 (Additive.ofMul (originalBasis i.castSucc))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinates_injective : Function.Injective coordinates := by
  intro χ ψ h
  have hfirst : ∀ i : Fin 3,
      χ.1 (Additive.ofMul (originalBasis i.castSucc)) =
        ψ.1 (Additive.ofMul (originalBasis i.castSucc)) := congrFun h
  have hall : ∀ j : Fin 4, χ.1 (Additive.ofMul (originalBasis j)) =
      ψ.1 (Additive.ofMul (originalBasis j)) := by
    intro j
    fin_cases j
    · exact hfirst 0
    · exact hfirst 1
    · exact hfirst 2
    · change χ.1 (Additive.ofMul (originalBasis 3)) = ψ.1 (Additive.ofMul (originalBasis 3))
      rw [fourth_value_eq_first, fourth_value_eq_first]
      exact hfirst 0
  apply Subtype.ext
  apply AddMonoidHom.toMultiplicativeRight.injective
  apply MonoidHom.eq_of_eqOn_dense originalBasis_full
  rintro _ ⟨j, rfl⟩
  exact congrArg Multiplicative.ofAdd (hall j)

/-- This is a full coordinate equivalence for invariant derived
characters; it does not assert that these characters extend to Original. -/
def coordinateEquiv : Characters ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  LinearEquiv.ofBijective coordinates ⟨coordinates_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ZMod 2) (V := Characters) (V₂ := Fin 3 → ZMod 2) (f := coordinates) (by
      rw [BinaryCarrierDerivedRadical16T1082.relative_character_rank]
      simp)).mp coordinates_injective⟩

end SymmetricSubgroupAsymptotics.BinaryCarrierDerivedCharacters16T1082

end
end

end

section

@[expose] public section

/-! Complete coordinates on the actual whole-original-group invariant
derived characters. Every relation is certified modulo the original
relative radical on the original sixteen points. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerivedCharacters16T1083

abbrev Original := BinaryCarrierDerivedOrder16T1083.Original
abbrev D := commutator Original
abbrev Characters := primeRelativeCharacters 2 D
abbrev g := BinaryActionData16.node1083Generators
abbrev words := BinaryCarrierDerivedOrder16T1083.basisWords
abbrev basis := derivedWordGenerators g words

def originalBasis (j : Fin 4) : D :=
  ⟨basis j, (words j).eval_mem_commutator (closureGenerators g)⟩

theorem originalBasis_full : Subgroup.closure (Set.range originalBasis) = ⊤ := by
  apply Subgroup.map_injective D.subtype_injective
  rw [MonoidHom.map_closure]
  have himage : D.subtype '' Set.range originalBasis = Set.range basis := by
    ext x
    constructor
    · rintro ⟨b, ⟨j, rfl⟩, rfl⟩
      exact Set.mem_range_self j
    · rintro ⟨j, rfl⟩
      exact ⟨originalBasis j, Set.mem_range_self j, rfl⟩
  rw [himage, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact BinaryCarrierDerivedOrder16T1083.certificate.subgroup_eq_commutator

def selected : Fin 3 → Fin 4 := ![1,2,3]
def quotientWords : Fin 4 → List (Fin 3) := ![[],[0],[1],[2]]
private def residueRow : Fin 4 → Fin 2 := ![1,0,0,0]

private theorem relation_pointwise : ∀ (j : Fin 4) (x : Fin 16),
    BinaryCarrierDerivedRadical16T1083.ambientRows (residueRow j) x =
      (BinaryCarrierDerivedRadical16T1083.ambientBasis j *
        (((quotientWords j).map
          (BinaryCarrierDerivedRadical16T1083.ambientBasis ∘ selected)).prod)⁻¹) x := by
  decide +kernel

theorem quotientWords_mem_radical (j : Fin 4) :
    ((originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹ : D) : Original) ∈
      primeRelativeRadical 2 D := by
  have he :
      ((originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹ : D) : Original) =
        BinaryCarrierDerivedRadical16T1083.elements (residueRow j) := by
    apply Subtype.ext
    let projection : D →* Equiv.Perm (Fin 16) := Original.subtype.comp D.subtype
    change projection (originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹) =
      (BinaryCarrierDerivedRadical16T1083.elements (residueRow j) : Equiv.Perm (Fin 16))
    have hf : projection ∘ (originalBasis ∘ selected) =
        BinaryCarrierDerivedRadical16T1083.ambientBasis ∘ selected := by
      funext i
      exact BinaryCarrierDerivedRadical16T1083.basis_coe (selected i)
    have hb : projection (originalBasis j) = BinaryCarrierDerivedRadical16T1083.ambientBasis j :=
      BinaryCarrierDerivedRadical16T1083.basis_coe j
    rw [map_mul, map_inv, map_list_prod, List.map_map, hf, hb,
      BinaryCarrierDerivedRadical16T1083.elements_coe]
    exact (Equiv.ext (relation_pointwise j)).symm
  rw [he]
  exact BinaryCarrierDerivedRadical16T1083.elements_mem_radical _

def coordinates : Characters →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  primeRelativeCharacterCoordinates 2 D originalBasis selected

@[simp] theorem coordinates_apply (χ : Characters) (i : Fin 3) :
    coordinates χ i = χ.1 (Additive.ofMul (originalBasis (selected i))) := rfl

theorem originalBasis_value (χ : Characters) (j : Fin 4) :
    χ.1 (Additive.ofMul (originalBasis j)) = ((quotientWords j).map (coordinates χ)).sum :=
  primeRelativeCharacter_generator_values 2 D originalBasis selected quotientWords
    quotientWords_mem_radical χ j

theorem coordinates_injective : Function.Injective coordinates :=
  primeRelativeCharacterCoordinates_injective 2 D originalBasis originalBasis_full selected quotientWords
    quotientWords_mem_radical

def coordinateEquiv : Characters ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  primeRelativeCharacterCoordinateEquiv 2 D originalBasis originalBasis_full selected quotientWords
    quotientWords_mem_radical BinaryCarrierDerivedRadical16T1083.relative_character_rank

end SymmetricSubgroupAsymptotics.BinaryCarrierDerivedCharacters16T1083

end
end

end

section

@[expose] public section

/-! Complete coordinates on the actual whole-original-group invariant
derived characters. Every relation is certified modulo the original
relative radical on the original sixteen points. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerivedCharacters16T1084

abbrev Original := BinaryCarrierDerivedOrder16T1084.Original
abbrev D := commutator Original
abbrev Characters := primeRelativeCharacters 2 D
abbrev g := BinaryActionData16.node1084Generators
abbrev words := BinaryCarrierDerivedOrder16T1084.basisWords
abbrev basis := derivedWordGenerators g words

def originalBasis (j : Fin 4) : D :=
  ⟨basis j, (words j).eval_mem_commutator (closureGenerators g)⟩

theorem originalBasis_full : Subgroup.closure (Set.range originalBasis) = ⊤ := by
  apply Subgroup.map_injective D.subtype_injective
  rw [MonoidHom.map_closure]
  have himage : D.subtype '' Set.range originalBasis = Set.range basis := by
    ext x
    constructor
    · rintro ⟨b, ⟨j, rfl⟩, rfl⟩
      exact Set.mem_range_self j
    · rintro ⟨j, rfl⟩
      exact ⟨originalBasis j, Set.mem_range_self j, rfl⟩
  rw [himage, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact BinaryCarrierDerivedOrder16T1084.certificate.subgroup_eq_commutator

def selected : Fin 3 → Fin 4 := ![1,2,3]
def quotientWords : Fin 4 → List (Fin 3) := ![[],[0],[1],[2]]
def residueRow : Fin 4 → Fin 2 := ![1,0,0,0]

private theorem relation_pointwise : ∀ (j : Fin 4) (x : Fin 16),
    BinaryCarrierDerivedRadical16T1084.ambientRows (residueRow j) x =
      (BinaryCarrierDerivedRadical16T1084.ambientBasis j *
        (((quotientWords j).map
          (BinaryCarrierDerivedRadical16T1084.ambientBasis ∘ selected)).prod)⁻¹) x := by
  decide +kernel

theorem quotientWords_mem_radical (j : Fin 4) :
    ((originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹ : D) : Original) ∈
      primeRelativeRadical 2 D := by
  have he :
      ((originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹ : D) : Original) =
        BinaryCarrierDerivedRadical16T1084.elements (residueRow j) := by
    apply Subtype.ext
    let projection : D →* Equiv.Perm (Fin 16) := Original.subtype.comp D.subtype
    change projection (originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹) =
      (BinaryCarrierDerivedRadical16T1084.elements (residueRow j) : Equiv.Perm (Fin 16))
    have hf : projection ∘ (originalBasis ∘ selected) =
        BinaryCarrierDerivedRadical16T1084.ambientBasis ∘ selected := by
      funext i
      exact BinaryCarrierDerivedRadical16T1084.basis_coe (selected i)
    have hb : projection (originalBasis j) = BinaryCarrierDerivedRadical16T1084.ambientBasis j :=
      BinaryCarrierDerivedRadical16T1084.basis_coe j
    rw [map_mul, map_inv, map_list_prod, List.map_map, hf, hb,
      BinaryCarrierDerivedRadical16T1084.elements_coe]
    exact (Equiv.ext (relation_pointwise j)).symm
  rw [he]
  exact BinaryCarrierDerivedRadical16T1084.elements_mem_radical _

def coordinates : Characters →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  primeRelativeCharacterCoordinates 2 D originalBasis selected

@[simp] theorem coordinates_apply (χ : Characters) (i : Fin 3) :
    coordinates χ i = χ.1 (Additive.ofMul (originalBasis (selected i))) := rfl

theorem originalBasis_value (χ : Characters) (j : Fin 4) :
    χ.1 (Additive.ofMul (originalBasis j)) = ((quotientWords j).map (coordinates χ)).sum :=
  primeRelativeCharacter_generator_values 2 D originalBasis selected quotientWords
    quotientWords_mem_radical χ j

theorem coordinates_injective : Function.Injective coordinates :=
  primeRelativeCharacterCoordinates_injective 2 D originalBasis originalBasis_full selected quotientWords
    quotientWords_mem_radical

def coordinateEquiv : Characters ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  primeRelativeCharacterCoordinateEquiv 2 D originalBasis originalBasis_full selected quotientWords
    quotientWords_mem_radical BinaryCarrierDerivedRadical16T1084.relative_character_rank

end SymmetricSubgroupAsymptotics.BinaryCarrierDerivedCharacters16T1084

end
end

end

section

@[expose] public section

/-! Complete coordinates on the actual whole-original-group invariant
derived characters. Every relation is certified modulo the original
relative radical on the original sixteen points. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerivedCharacters16T1332

abbrev Original := BinaryCarrierDerivedOrder16T1332.Original
abbrev D := commutator Original
abbrev Characters := primeRelativeCharacters 2 D
abbrev g := BinaryActionData16.node1332Generators
abbrev words := BinaryCarrierDerivedOrder16T1332.basisWords
abbrev basis := derivedWordGenerators g words

def originalBasis (j : Fin 6) : D :=
  ⟨basis j, (words j).eval_mem_commutator (closureGenerators g)⟩

theorem originalBasis_full : Subgroup.closure (Set.range originalBasis) = ⊤ := by
  apply Subgroup.map_injective D.subtype_injective
  rw [MonoidHom.map_closure]
  have himage : D.subtype '' Set.range originalBasis = Set.range basis := by
    ext x
    constructor
    · rintro ⟨b, ⟨j, rfl⟩, rfl⟩
      exact Set.mem_range_self j
    · rintro ⟨j, rfl⟩
      exact ⟨originalBasis j, Set.mem_range_self j, rfl⟩
  rw [himage, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact BinaryCarrierDerivedOrder16T1332.certificate.subgroup_eq_commutator

def selected : Fin 4 → Fin 6 := ![1,3,4,5]
def quotientWords : Fin 6 → List (Fin 4) := ![[],[0],[],[1],[2],[3]]
def residueRow : Fin 6 → Fin 4 := ![3,0,2,0,0,0]

private theorem relation_pointwise : ∀ (j : Fin 6) (x : Fin 16),
    BinaryCarrierDerivedRadical16T1332.ambientRows (residueRow j) x =
      (BinaryCarrierDerivedRadical16T1332.ambientBasis j *
        (((quotientWords j).map
          (BinaryCarrierDerivedRadical16T1332.ambientBasis ∘ selected)).prod)⁻¹) x := by
  decide +kernel

theorem quotientWords_mem_radical (j : Fin 6) :
    ((originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹ : D) : Original) ∈
      primeRelativeRadical 2 D := by
  have he :
      ((originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹ : D) : Original) =
        BinaryCarrierDerivedRadical16T1332.elements (residueRow j) := by
    apply Subtype.ext
    let projection : D →* Equiv.Perm (Fin 16) := Original.subtype.comp D.subtype
    change projection (originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹) =
      (BinaryCarrierDerivedRadical16T1332.elements (residueRow j) : Equiv.Perm (Fin 16))
    have hf : projection ∘ (originalBasis ∘ selected) =
        BinaryCarrierDerivedRadical16T1332.ambientBasis ∘ selected := by
      funext i
      exact BinaryCarrierDerivedRadical16T1332.basis_coe (selected i)
    have hb : projection (originalBasis j) = BinaryCarrierDerivedRadical16T1332.ambientBasis j :=
      BinaryCarrierDerivedRadical16T1332.basis_coe j
    rw [map_mul, map_inv, map_list_prod, List.map_map, hf, hb,
      BinaryCarrierDerivedRadical16T1332.elements_coe]
    exact (Equiv.ext (relation_pointwise j)).symm
  rw [he]
  exact BinaryCarrierDerivedRadical16T1332.elements_mem_radical _

def coordinates : Characters →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  primeRelativeCharacterCoordinates 2 D originalBasis selected

@[simp] theorem coordinates_apply (χ : Characters) (i : Fin 4) :
    coordinates χ i = χ.1 (Additive.ofMul (originalBasis (selected i))) := rfl

theorem originalBasis_value (χ : Characters) (j : Fin 6) :
    χ.1 (Additive.ofMul (originalBasis j)) = ((quotientWords j).map (coordinates χ)).sum :=
  primeRelativeCharacter_generator_values 2 D originalBasis selected quotientWords
    quotientWords_mem_radical χ j

theorem coordinates_injective : Function.Injective coordinates :=
  primeRelativeCharacterCoordinates_injective 2 D originalBasis originalBasis_full selected quotientWords
    quotientWords_mem_radical

def coordinateEquiv : Characters ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  primeRelativeCharacterCoordinateEquiv 2 D originalBasis originalBasis_full selected quotientWords
    quotientWords_mem_radical BinaryCarrierDerivedRadical16T1332.relative_character_rank

end SymmetricSubgroupAsymptotics.BinaryCarrierDerivedCharacters16T1332

end
end

end

section

@[expose] public section

/-! Complete coordinates on the actual whole-original-group invariant
derived characters. Every relation is certified modulo the original
relative radical on the original sixteen points. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerivedCharacters16T1547

abbrev Original := BinaryCarrierDerivedOrder16T1547.Original
abbrev D := commutator Original
abbrev Characters := primeRelativeCharacters 2 D
abbrev g := BinaryActionData16.node1547Generators
abbrev words := BinaryCarrierDerivedOrder16T1547.basisWords
abbrev basis := derivedWordGenerators g words

def originalBasis (j : Fin 5) : D :=
  ⟨basis j, (words j).eval_mem_commutator (closureGenerators g)⟩

theorem originalBasis_full : Subgroup.closure (Set.range originalBasis) = ⊤ := by
  apply Subgroup.map_injective D.subtype_injective
  rw [MonoidHom.map_closure]
  have himage : D.subtype '' Set.range originalBasis = Set.range basis := by
    ext x
    constructor
    · rintro ⟨b, ⟨j, rfl⟩, rfl⟩
      exact Set.mem_range_self j
    · rintro ⟨j, rfl⟩
      exact ⟨originalBasis j, Set.mem_range_self j, rfl⟩
  rw [himage, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact BinaryCarrierDerivedOrder16T1547.certificate.subgroup_eq_commutator

def selected : Fin 3 → Fin 5 := ![0,1,2]
def quotientWords : Fin 5 → List (Fin 3) := ![[0],[1],[2],[1],[0]]
def residueRow : Fin 5 → Fin 8 := ![0,0,0,3,2]

private theorem relation_pointwise : ∀ (j : Fin 5) (x : Fin 16),
    BinaryCarrierDerivedRadical16T1547.ambientRows (residueRow j) x =
      (BinaryCarrierDerivedRadical16T1547.ambientBasis j *
        (((quotientWords j).map
          (BinaryCarrierDerivedRadical16T1547.ambientBasis ∘ selected)).prod)⁻¹) x := by
  decide +kernel

theorem quotientWords_mem_radical (j : Fin 5) :
    ((originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹ : D) : Original) ∈
      primeRelativeRadical 2 D := by
  have he :
      ((originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹ : D) : Original) =
        BinaryCarrierDerivedRadical16T1547.elements (residueRow j) := by
    apply Subtype.ext
    let projection : D →* Equiv.Perm (Fin 16) := Original.subtype.comp D.subtype
    change projection (originalBasis j * (((quotientWords j).map (originalBasis ∘ selected)).prod)⁻¹) =
      (BinaryCarrierDerivedRadical16T1547.elements (residueRow j) : Equiv.Perm (Fin 16))
    have hf : projection ∘ (originalBasis ∘ selected) =
        BinaryCarrierDerivedRadical16T1547.ambientBasis ∘ selected := by
      funext i
      exact BinaryCarrierDerivedRadical16T1547.basis_coe (selected i)
    have hb : projection (originalBasis j) = BinaryCarrierDerivedRadical16T1547.ambientBasis j :=
      BinaryCarrierDerivedRadical16T1547.basis_coe j
    rw [map_mul, map_inv, map_list_prod, List.map_map, hf, hb,
      BinaryCarrierDerivedRadical16T1547.elements_coe]
    exact (Equiv.ext (relation_pointwise j)).symm
  rw [he]
  exact BinaryCarrierDerivedRadical16T1547.elements_mem_radical _

def coordinates : Characters →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  primeRelativeCharacterCoordinates 2 D originalBasis selected

@[simp] theorem coordinates_apply (χ : Characters) (i : Fin 3) :
    coordinates χ i = χ.1 (Additive.ofMul (originalBasis (selected i))) := rfl

theorem originalBasis_value (χ : Characters) (j : Fin 5) :
    χ.1 (Additive.ofMul (originalBasis j)) = ((quotientWords j).map (coordinates χ)).sum :=
  primeRelativeCharacter_generator_values 2 D originalBasis selected quotientWords
    quotientWords_mem_radical χ j

theorem coordinates_injective : Function.Injective coordinates :=
  primeRelativeCharacterCoordinates_injective 2 D originalBasis originalBasis_full selected quotientWords
    quotientWords_mem_radical

def coordinateEquiv : Characters ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  primeRelativeCharacterCoordinateEquiv 2 D originalBasis originalBasis_full selected quotientWords
    quotientWords_mem_radical BinaryCarrierDerivedRadical16T1547.relative_character_rank

end SymmetricSubgroupAsymptotics.BinaryCarrierDerivedCharacters16T1547

end
end

end
