module

public import SymmetricSubgroupAsymptotics.Binary.BinaryActionRegistry8
section

@[expose] public section

/-! All original index-two transitive children of b8_1, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T1
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T1.certificate
private def values (bits : Fin 1 → Bool) (i : Fin 8) : Bool :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 0) else true) else (if i.val < 3 then (true == bits 0) else true)) else (if i.val < 6 then (if i.val < 5 then (true == bits 0) else true) else (if i.val < 7 then (true == bits 0) else true)))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward1 (i : Fin 8) : Fin 8 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7)))
private def backward1 (j : Fin 8) : Fin 8 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7)))
private theorem forward_checked1 : ∀ i,
    characters.values (binaryAssignment (1 : Fin 2)) i = true →
    registry.rows 0 (forward1 i) = permutationConjugateCode conjugator1 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked1 : ∀ j,
    characters.values (binaryAssignment (1 : Fin 2)) (backward1 j) = true ∧
    registry.rows 0 j = permutationConjugateCode conjugator1 (C.rows (backward1 j)) :=
  (by decide +kernel)

private theorem checked : ∀ bits : Fin 1 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 1 bits
  fin_cases b
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (0 : Fin 2)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨0,conjugator1,
      fun i hi => ⟨forward1 i,forward_checked1 i hi⟩,
      fun j => ⟨backward1 j,backward_checked1 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T1.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T1.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T1

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_2, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T2
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T2.certificate
private def values (bits : Fin 2 → Bool) (i : Fin 8) : Bool :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 0) else true) else (if i.val < 3 then (true == bits 0) else (true == bits 1))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 7 then ((true == bits 0) == bits 1) else true)))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 8) : Fin 8 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7)))
private def backward3 (j : Fin 8) : Fin 8 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7)))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 4)) i = true →
    registry.rows 1 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 4)) (backward3 j) = true ∧
    registry.rows 1 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private theorem checked : ∀ bits : Fin 2 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 2 bits
  fin_cases b
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (0 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (2 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨1,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T2.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T2.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T2

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_3, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T3
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T3.certificate
private def values (bits : Fin 3 → Bool) (i : Fin 8) : Bool :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 0) else (true == bits 1)) else (if i.val < 3 then ((true == bits 0) == bits 1) else (true == bits 2))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 0) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 7 then (((true == bits 0) == bits 1) == bits 2) else true)))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 8) : Fin 8 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7)))
private def backward7 (j : Fin 8) : Fin 8 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7)))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 8)) i = true →
    registry.rows 2 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 8)) (backward7 j) = true ∧
    registry.rows 2 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (by decide +kernel)

private theorem checked : ∀ bits : Fin 3 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 3 bits
  fin_cases b
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (0 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (2 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (3 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (4 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (5 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (6 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨2,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T3.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T3.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T3

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_4, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T4
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T4.certificate
private def values (bits : Fin 2 → Bool) (i : Fin 8) : Bool :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 0) else true) else (if i.val < 3 then (true == bits 0) else ((true == bits 0) == bits 1))) else (if i.val < 6 then (if i.val < 5 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 7 then (true == bits 1) else true)))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 8) : Fin 8 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7)))
private def backward3 (j : Fin 8) : Fin 8 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7)))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 4)) i = true →
    registry.rows 3 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 4)) (backward3 j) = true ∧
    registry.rows 3 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private theorem checked : ∀ bits : Fin 2 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 2 bits
  fin_cases b
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (0 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (2 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨3,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T4.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T4.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T4

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_5, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T5
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T5.certificate
private def values (bits : Fin 2 → Bool) (i : Fin 8) : Bool :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 0) else true) else (if i.val < 3 then (true == bits 0) else (true == bits 1))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 7 then ((true == bits 0) == bits 1) else true)))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 8) : Fin 8 :=
  (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7)))
private def backward3 (j : Fin 8) : Fin 8 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7)))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 4)) i = true →
    registry.rows 4 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 4)) (backward3 j) = true ∧
    registry.rows 4 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private theorem checked : ∀ bits : Fin 2 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 2 bits
  fin_cases b
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (0 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (2 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨4,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T5.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T5

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_6, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T6
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T6.certificate
private def values (bits : Fin 2 → Bool) (i : Fin 16) : Bool :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 1) else (true == bits 0)) else (if i.val < 3 then true else ((true == bits 0) == bits 1))) else (if i.val < 6 then (if i.val < 5 then (true == bits 0) else (true == bits 1)) else (if i.val < 7 then true else ((true == bits 0) == bits 1)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then (true == bits 0) else (true == bits 1)) else (if i.val < 11 then true else ((true == bits 0) == bits 1))) else (if i.val < 14 then (if i.val < 13 then (true == bits 0) else (true == bits 1)) else (if i.val < 15 then ((true == bits 0) == bits 1) else true))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward1 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 0) else (if i.val < 15 then 0 else 7))))
private def backward1 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 1 else 2) else (if j.val < 3 then 4 else 6)) else (if j.val < 6 then (if j.val < 5 then 8 else 10) else (if j.val < 7 then 12 else 15)))
private theorem forward_checked1 : ∀ i,
    characters.values (binaryAssignment (1 : Fin 4)) i = true →
    registry.rows 0 (forward1 i) = permutationConjugateCode conjugator1 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked1 : ∀ j,
    characters.values (binaryAssignment (1 : Fin 4)) (backward1 j) = true ∧
    registry.rows 0 j = permutationConjugateCode conjugator1 (C.rows (backward1 j)) :=
  (by decide +kernel)

private def conjugator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,3,7,6,2,5,1,4] : Array (Fin 8))[x.val]!
  invFun x := (#[0,6,4,1,7,5,3,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward2 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 5 else 0) else (if i.val < 3 then 2 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 4) else (if i.val < 7 then 1 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 3) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 0 else 7))))
private def backward2 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 10 else 6) else (if j.val < 3 then 2 else 9)) else (if j.val < 6 then (if j.val < 5 then 5 else 0) else (if j.val < 7 then 13 else 15)))
private theorem forward_checked2 : ∀ i,
    characters.values (binaryAssignment (2 : Fin 4)) i = true →
    registry.rows 3 (forward2 i) = permutationConjugateCode conjugator2 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked2 : ∀ j,
    characters.values (binaryAssignment (2 : Fin 4)) (backward2 j) = true ∧
    registry.rows 3 j = permutationConjugateCode conjugator2 (C.rows (backward2 j)) :=
  (by decide +kernel)

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15))))
private def backward3 (j : Fin 16) : Fin 16 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 4)) i = true →
    registry.rows 5 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 4)) (backward3 j) = true ∧
    registry.rows 5 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private theorem checked : ∀ bits : Fin 2 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 2 bits
  fin_cases b
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (0 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨0,conjugator1,
      fun i hi => ⟨forward1 i,forward_checked1 i hi⟩,
      fun j => ⟨backward1 j,backward_checked1 j⟩⟩
  · intro _ _
    exact ⟨3,conjugator2,
      fun i hi => ⟨forward2 i,forward_checked2 i hi⟩,
      fun j => ⟨backward2 j,backward_checked2 j⟩⟩
  · intro _ _
    exact ⟨5,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T6.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T6.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T6

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_7, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T7
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T7.certificate
private def values (bits : Fin 2 → Bool) (i : Fin 16) : Bool :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then ((true == bits 0) == bits 1) else (true == bits 0)) else (if i.val < 3 then true else (true == bits 1))) else (if i.val < 6 then (if i.val < 5 then (true == bits 0) else ((true == bits 0) == bits 1)) else (if i.val < 7 then true else (true == bits 1)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then (true == bits 0) else ((true == bits 0) == bits 1)) else (if i.val < 11 then (true == bits 1) else true)) else (if i.val < 14 then (if i.val < 13 then ((true == bits 0) == bits 1) else (true == bits 0)) else (if i.val < 15 then (true == bits 1) else true))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,6,7,4,5,2,3] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,6,7,4,5,2,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 4 else 0) else (if i.val < 3 then 5 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 2) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 0 else 1)) else (if i.val < 14 then (if i.val < 13 then 6 else 0) else (if i.val < 15 then 0 else 7))))
private def backward0 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 9 else 11) else (if j.val < 3 then 5 else 6)) else (if j.val < 6 then (if j.val < 5 then 0 else 2) else (if j.val < 7 then 12 else 15)))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 4)) i = true →
    registry.rows 0 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 4)) (backward0 j) = true ∧
    registry.rows 0 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (by decide +kernel)

private def conjugator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward1 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 0 else 5)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 0 else 7))))
private def backward1 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 1 else 2) else (if j.val < 3 then 4 else 6)) else (if j.val < 6 then (if j.val < 5 then 8 else 11) else (if j.val < 7 then 13 else 15)))
private theorem forward_checked1 : ∀ i,
    characters.values (binaryAssignment (1 : Fin 4)) i = true →
    registry.rows 0 (forward1 i) = permutationConjugateCode conjugator1 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked1 : ∀ j,
    characters.values (binaryAssignment (1 : Fin 4)) (backward1 j) = true ∧
    registry.rows 0 j = permutationConjugateCode conjugator1 (C.rows (backward1 j)) :=
  (by decide +kernel)

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15))))
private def backward3 (j : Fin 16) : Fin 16 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 4)) i = true →
    registry.rows 6 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 4)) (backward3 j) = true ∧
    registry.rows 6 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private theorem checked : ∀ bits : Fin 2 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 2 bits
  fin_cases b
  · intro _ _
    exact ⟨0,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ _
    exact ⟨0,conjugator1,
      fun i hi => ⟨forward1 i,forward_checked1 i hi⟩,
      fun j => ⟨backward1 j,backward_checked1 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (2 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨6,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T7.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T7.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T7

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_8, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T8
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T8.certificate
private def values (bits : Fin 2 → Bool) (i : Fin 16) : Bool :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then ((true == bits 0) == bits 1) else (true == bits 0)) else (if i.val < 3 then true else (true == bits 1))) else (if i.val < 6 then (if i.val < 5 then (true == bits 0) else ((true == bits 0) == bits 1)) else (if i.val < 7 then (true == bits 1) else true))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ((true == bits 0) == bits 1) else (true == bits 0)) else (if i.val < 11 then (true == bits 1) else true)) else (if i.val < 14 then (if i.val < 13 then ((true == bits 0) == bits 1) else (true == bits 0)) else (if i.val < 15 then (true == bits 1) else true))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,7,4,2,3,1,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,6,4,5,3,1,7,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 5 else 0) else (if i.val < 3 then 2 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 4) else (if i.val < 7 then 0 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 3 else 0) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 0) else (if i.val < 15 then 0 else 7))))
private def backward0 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 11 else 7) else (if j.val < 3 then 2 else 8)) else (if j.val < 6 then (if j.val < 5 then 5 else 0) else (if j.val < 7 then 12 else 15)))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 4)) i = true →
    registry.rows 4 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 4)) (backward0 j) = true ∧
    registry.rows 4 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (by decide +kernel)

private def conjugator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward1 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 0 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 4) else (if i.val < 11 then 0 else 5)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 0 else 7))))
private def backward1 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 1 else 2) else (if j.val < 3 then 4 else 7)) else (if j.val < 6 then (if j.val < 5 then 9 else 11) else (if j.val < 7 then 13 else 15)))
private theorem forward_checked1 : ∀ i,
    characters.values (binaryAssignment (1 : Fin 4)) i = true →
    registry.rows 0 (forward1 i) = permutationConjugateCode conjugator1 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked1 : ∀ j,
    characters.values (binaryAssignment (1 : Fin 4)) (backward1 j) = true ∧
    registry.rows 0 j = permutationConjugateCode conjugator1 (C.rows (backward1 j)) :=
  (by decide +kernel)

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15))))
private def backward3 (j : Fin 16) : Fin 16 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 4)) i = true →
    registry.rows 7 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 4)) (backward3 j) = true ∧
    registry.rows 7 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private theorem checked : ∀ bits : Fin 2 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 2 bits
  fin_cases b
  · intro _ _
    exact ⟨4,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ _
    exact ⟨0,conjugator1,
      fun i hi => ⟨forward1 i,forward_checked1 i hi⟩,
      fun j => ⟨backward1 j,backward_checked1 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (2 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨7,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T8.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T8.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T8

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_9, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T9
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T9.certificate
private def values (bits : Fin 4 → Bool) (i : Fin 16) : Bool :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 0) else ((true == bits 0) == bits 3)) else (if i.val < 3 then ((true == bits 1) == bits 3) else (true == bits 1))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 0) == bits 1) else (((true == bits 0) == bits 1) == bits 3)) else (if i.val < 7 then ((true == bits 2) == bits 3) else (true == bits 2)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ((true == bits 0) == bits 2) else ((true == bits 2) == bits 3)) else (if i.val < 11 then ((true == bits 1) == bits 2) else (((true == bits 1) == bits 2) == bits 3))) else (if i.val < 14 then (if i.val < 13 then (((true == bits 1) == bits 2) == bits 3) else (((true == bits 0) == bits 1) == bits 2)) else (if i.val < 15 then (true == bits 3) else true))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,3,7,1,6,4,2] : Array (Fin 8))[x.val]!
  invFun x := (#[0,4,7,2,6,1,5,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward1 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 0) else (if i.val < 3 then 4 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 6) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 2) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 3) else (if i.val < 15 then 0 else 7))))
private def backward1 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 6 else 0) else (if j.val < 3 then 9 else 13)) else (if j.val < 6 then (if j.val < 5 then 2 else 10) else (if j.val < 7 then 5 else 15)))
private theorem forward_checked1 : ∀ i,
    characters.values (binaryAssignment (1 : Fin 16)) i = true →
    registry.rows 3 (forward1 i) = permutationConjugateCode conjugator1 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked1 : ∀ j,
    characters.values (binaryAssignment (1 : Fin 16)) (backward1 j) = true ∧
    registry.rows 3 j = permutationConjugateCode conjugator1 (C.rows (backward1 j)) :=
  (by decide +kernel)

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,6,4,1,7,5,3,2] : Array (Fin 8))[x.val]!
  invFun x := (#[0,3,7,6,2,5,1,4] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 0) else (if i.val < 3 then 0 else 3)) else (if i.val < 6 then (if i.val < 5 then 5 else 0) else (if i.val < 7 then 2 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 0 else 6)) else (if i.val < 14 then (if i.val < 13 then 4 else 0) else (if i.val < 15 then 0 else 7))))
private def backward3 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 9 else 0) else (if j.val < 3 then 6 else 3)) else (if j.val < 6 then (if j.val < 5 then 12 else 4) else (if j.val < 7 then 11 else 15)))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 16)) i = true →
    registry.rows 1 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 16)) (backward3 j) = true ∧
    registry.rows 1 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private def conjugator5 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,3,6,4,7,1,2] : Array (Fin 8))[x.val]!
  invFun x := (#[0,6,7,2,4,1,3,5] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward5 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 0) else (if i.val < 3 then 4 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 6) else (if i.val < 7 then 0 else 5))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 3 else 0) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 2 else 0) else (if i.val < 15 then 0 else 7))))
private def backward5 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 11 else 0) else (if j.val < 3 then 12 else 8)) else (if j.val < 6 then (if j.val < 5 then 2 else 7) else (if j.val < 7 then 5 else 15)))
private theorem forward_checked5 : ∀ i,
    characters.values (binaryAssignment (5 : Fin 16)) i = true →
    registry.rows 3 (forward5 i) = permutationConjugateCode conjugator5 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked5 : ∀ j,
    characters.values (binaryAssignment (5 : Fin 16)) (backward5 j) = true ∧
    registry.rows 3 j = permutationConjugateCode conjugator5 (C.rows (backward5 j)) :=
  (by decide +kernel)

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 0 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 0 else 7))))
private def backward7 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 3) else (if j.val < 3 then 4 else 7)) else (if j.val < 6 then (if j.val < 5 then 8 else 10) else (if j.val < 7 then 13 else 15)))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 16)) i = true →
    registry.rows 2 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 16)) (backward7 j) = true ∧
    registry.rows 2 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (by decide +kernel)

private def conjugator15 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward15 (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15))))
private def backward15 (j : Fin 16) : Fin 16 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15))))
private theorem forward_checked15 : ∀ i,
    characters.values (binaryAssignment (15 : Fin 16)) i = true →
    registry.rows 8 (forward15 i) = permutationConjugateCode conjugator15 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked15 : ∀ j,
    characters.values (binaryAssignment (15 : Fin 16)) (backward15 j) = true ∧
    registry.rows 8 j = permutationConjugateCode conjugator15 (C.rows (backward15 j)) :=
  (by decide +kernel)

private theorem checked : ∀ bits : Fin 4 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 4 bits
  fin_cases b
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (0 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (0 : Fin 16)) i ==
        binaryAssignment (0 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨3,conjugator1,
      fun i hi => ⟨forward1 i,forward_checked1 i hi⟩,
      fun j => ⟨backward1 j,backward_checked1 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (2 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (2 : Fin 16)) i ==
        binaryAssignment (2 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨1,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (4 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (4 : Fin 16)) i ==
        binaryAssignment (4 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨3,conjugator5,
      fun i hi => ⟨forward5 i,forward_checked5 i hi⟩,
      fun j => ⟨backward5 j,backward_checked5 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (6 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (6 : Fin 16)) i ==
        binaryAssignment (6 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨2,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (8 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (8 : Fin 16)) i ==
        binaryAssignment (8 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (9 : Fin 16)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (10 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (10 : Fin 16)) i ==
        binaryAssignment (10 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (11 : Fin 16)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (12 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (12 : Fin 16)) i ==
        binaryAssignment (12 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (13 : Fin 16)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (14 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (14 : Fin 16)) i ==
        binaryAssignment (14 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨8,conjugator15,
      fun i hi => ⟨forward15 i,forward_checked15 i hi⟩,
      fun j => ⟨backward15 j,backward_checked15 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T9.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T9

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_10, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T10
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T10.certificate
private def values (bits : Fin 2 → Bool) (i : Fin 16) : Bool :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 3 then (true == bits 0) else true)) else (if i.val < 6 then (if i.val < 5 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 7 then true else (true == bits 0)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 11 then true else (true == bits 0))) else (if i.val < 14 then (if i.val < 13 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 15 then (true == bits 0) else true))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,4,3,6,7,2,1] : Array (Fin 8))[x.val]!
  invFun x := (#[0,7,6,3,2,1,4,5] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 2) else (if i.val < 3 then 0 else 3)) else (if i.val < 6 then (if i.val < 5 then 6 else 0) else (if i.val < 7 then 5 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 1 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 0) else (if i.val < 15 then 0 else 7))))
private def backward0 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 13 else 10) else (if j.val < 3 then 1 else 3)) else (if j.val < 6 then (if j.val < 5 then 8 else 6) else (if j.val < 7 then 4 else 15)))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 4)) i = true →
    registry.rows 1 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 4)) (backward0 j) = true ∧
    registry.rows 1 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (by decide +kernel)

private def conjugator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward2 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 2) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 4) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 0) else (if i.val < 15 then 0 else 7))))
private def backward2 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 3) else (if j.val < 3 then 5 else 6)) else (if j.val < 6 then (if j.val < 5 then 9 else 10) else (if j.val < 7 then 12 else 15)))
private theorem forward_checked2 : ∀ i,
    characters.values (binaryAssignment (2 : Fin 4)) i = true →
    registry.rows 1 (forward2 i) = permutationConjugateCode conjugator2 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked2 : ∀ j,
    characters.values (binaryAssignment (2 : Fin 4)) (backward2 j) = true ∧
    registry.rows 1 j = permutationConjugateCode conjugator2 (C.rows (backward2 j)) :=
  (by decide +kernel)

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15))))
private def backward3 (j : Fin 16) : Fin 16 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 4)) i = true →
    registry.rows 9 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 4)) (backward3 j) = true ∧
    registry.rows 9 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private theorem checked : ∀ bits : Fin 2 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 2 bits
  fin_cases b
  · intro _ _
    exact ⟨1,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨1,conjugator2,
      fun i hi => ⟨forward2 i,forward_checked2 i hi⟩,
      fun j => ⟨backward2 j,backward_checked2 j⟩⟩
  · intro _ _
    exact ⟨9,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T10.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T10.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T10

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_11, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T11
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T11.certificate
private def values (bits : Fin 3 → Bool) (i : Fin 16) : Bool :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 3 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2)) else (if i.val < 7 then true else (true == bits 0)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 11 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 14 then (if i.val < 13 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 15 then (true == bits 0) else true))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,4,7,5,2,6,1,3] : Array (Fin 8))[x.val]!
  invFun x := (#[0,6,4,7,1,3,5,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 4) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 3 else 0) else (if i.val < 7 then 1 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 6 else 0) else (if i.val < 11 then 2 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 5) else (if i.val < 15 then 0 else 7))))
private def backward0 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 3 else 6) else (if j.val < 3 then 10 else 4)) else (if j.val < 6 then (if j.val < 5 then 1 else 13) else (if j.val < 7 then 8 else 15)))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 8)) i = true →
    registry.rows 3 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 8)) (backward0 j) = true ∧
    registry.rows 3 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (by decide +kernel)

private def conjugator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,3,7,6,2,5,1,4] : Array (Fin 8))[x.val]!
  invFun x := (#[0,6,4,1,7,5,3,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward2 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 3) else (if i.val < 3 then 2 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 6) else (if i.val < 7 then 1 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 5 else 0) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 4 else 0) else (if i.val < 15 then 0 else 7))))
private def backward2 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 11 else 6) else (if j.val < 3 then 2 else 1)) else (if j.val < 6 then (if j.val < 5 then 12 else 8) else (if j.val < 7 then 5 else 15)))
private theorem forward_checked2 : ∀ i,
    characters.values (binaryAssignment (2 : Fin 8)) i = true →
    registry.rows 1 (forward2 i) = permutationConjugateCode conjugator2 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked2 : ∀ j,
    characters.values (binaryAssignment (2 : Fin 8)) (backward2 j) = true ∧
    registry.rows 1 j = permutationConjugateCode conjugator2 (C.rows (backward2 j)) :=
  (by decide +kernel)

private def conjugator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,3,4,2,7,5,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,4,2,3,6,7,5] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward4 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 5 else 0) else (if i.val < 3 then 0 else 6)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 1 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 3) else (if i.val < 11 then 4 else 0)) else (if i.val < 14 then (if i.val < 13 then 2 else 0) else (if i.val < 15 then 0 else 7))))
private def backward4 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 5 else 6) else (if j.val < 3 then 12 else 9)) else (if j.val < 6 then (if j.val < 5 then 10 else 0) else (if j.val < 7 then 3 else 15)))
private theorem forward_checked4 : ∀ i,
    characters.values (binaryAssignment (4 : Fin 8)) i = true →
    registry.rows 4 (forward4 i) = permutationConjugateCode conjugator4 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked4 : ∀ j,
    characters.values (binaryAssignment (4 : Fin 8)) (backward4 j) = true ∧
    registry.rows 4 j = permutationConjugateCode conjugator4 (C.rows (backward4 j)) :=
  (by decide +kernel)

private def conjugator6 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,6,5,7,2,4,3,1] : Array (Fin 8))[x.val]!
  invFun x := (#[0,7,4,6,5,2,1,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward6 (i : Fin 16) : Fin 8 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 0) else (if i.val < 3 then 4 else 0)) else (if i.val < 6 then (if i.val < 5 then 3 else 0) else (if i.val < 7 then 1 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 0 else 6)) else (if i.val < 14 then (if i.val < 13 then 0 else 5) else (if i.val < 15 then 0 else 7))))
private def backward6 (j : Fin 8) : Fin 16 :=
  (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 9 else 6) else (if j.val < 3 then 0 else 4)) else (if j.val < 6 then (if j.val < 5 then 2 else 13) else (if j.val < 7 then 11 else 15)))
private theorem forward_checked6 : ∀ i,
    characters.values (binaryAssignment (6 : Fin 8)) i = true →
    registry.rows 1 (forward6 i) = permutationConjugateCode conjugator6 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked6 : ∀ j,
    characters.values (binaryAssignment (6 : Fin 8)) (backward6 j) = true ∧
    registry.rows 1 j = permutationConjugateCode conjugator6 (C.rows (backward6 j)) :=
  (by decide +kernel)

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 16) : Fin 16 :=
  (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15))))
private def backward7 (j : Fin 16) : Fin 16 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 8)) i = true →
    registry.rows 10 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (by decide +kernel)
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 8)) (backward7 j) = true ∧
    registry.rows 10 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (by decide +kernel)

private theorem checked : ∀ bits : Fin 3 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 3 bits
  fin_cases b
  · intro _ _
    exact ⟨3,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨1,conjugator2,
      fun i hi => ⟨forward2 i,forward_checked2 i hi⟩,
      fun j => ⟨backward2 j,backward_checked2 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (3 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨4,conjugator4,
      fun i hi => ⟨forward4 i,forward_checked4 i hi⟩,
      fun j => ⟨backward4 j,backward_checked4 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (5 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨1,conjugator6,
      fun i hi => ⟨forward6 i,forward_checked6 i hi⟩,
      fun j => ⟨backward6 j,backward_checked6 j⟩⟩
  · intro _ _
    exact ⟨10,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T11.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T11.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T11

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_15, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T15
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T15.certificate
private def values (bits : Fin 3 → Bool) (i : Fin 32) : Bool :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 2) else ((true == bits 0) == bits 1)) else (if i.val < 3 then ((true == bits 1) == bits 2) else (true == bits 0))) else (if i.val < 6 then (if i.val < 5 then true else ((true == bits 0) == bits 2)) else (if i.val < 7 then (true == bits 1) else (((true == bits 0) == bits 1) == bits 2)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then (true == bits 0) else (true == bits 2)) else (if i.val < 11 then ((true == bits 0) == bits 1) else ((true == bits 1) == bits 2))) else (if i.val < 14 then (if i.val < 13 then (((true == bits 0) == bits 1) == bits 2) else true) else (if i.val < 15 then ((true == bits 0) == bits 2) else (true == bits 1))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then ((true == bits 1) == bits 2) else (true == bits 0)) else (if i.val < 19 then (true == bits 2) else ((true == bits 0) == bits 1))) else (if i.val < 22 then (if i.val < 21 then (true == bits 1) else (((true == bits 0) == bits 1) == bits 2)) else (if i.val < 23 then true else ((true == bits 0) == bits 2)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then ((true == bits 0) == bits 1) else ((true == bits 1) == bits 2)) else (if i.val < 27 then (true == bits 0) else (true == bits 2))) else (if i.val < 30 then (if i.val < 29 then ((true == bits 0) == bits 2) else (true == bits 1)) else (if i.val < 31 then (((true == bits 0) == bits 1) == bits 2) else true)))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 11 else 10) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 13 else 12)) else (if i.val < 14 then (if i.val < 13 then 0 else 7) else (if i.val < 15 then 6 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 0) else (if i.val < 19 then 0 else 9)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 2 else 3))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 4 else 5) else (if i.val < 27 then 0 else 0)) else (if i.val < 30 then (if i.val < 29 then 14 else 0) else (if i.val < 31 then 0 else 15)))))
private def backward0 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 2 else 1) else (if j.val < 3 then 22 else 23)) else (if j.val < 6 then (if j.val < 5 then 24 else 25) else (if j.val < 7 then 14 else 13))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 19) else (if j.val < 11 then 5 else 4)) else (if j.val < 14 then (if j.val < 13 then 11 else 10) else (if j.val < 15 then 28 else 31))))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 8)) i = true →
    registry.rows 7 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 8)) (backward0 j) = true ∧
    registry.rows 7 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (by decide +kernel)

private def conjugator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward1 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 0 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 0 else 5)) else (if i.val < 14 then (if i.val < 13 then 6 else 7) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 9) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 10) else (if i.val < 23 then 11 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 12) else (if i.val < 27 then 13 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 14 else 15)))))
private def backward1 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 4 else 7)) else (if j.val < 6 then (if j.val < 5 then 8 else 11) else (if j.val < 7 then 12 else 13))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 17) else (if j.val < 11 then 21 else 22)) else (if j.val < 14 then (if j.val < 13 then 25 else 26) else (if j.val < 15 then 30 else 31))))
private theorem forward_checked1 : ∀ i,
    characters.values (binaryAssignment (1 : Fin 8)) i = true →
    registry.rows 7 (forward1 i) = permutationConjugateCode conjugator1 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked1 : ∀ j,
    characters.values (binaryAssignment (1 : Fin 8)) (backward1 j) = true ∧
    registry.rows 7 j = permutationConjugateCode conjugator1 (C.rows (backward1 j)) :=
  (by decide +kernel)

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 0 else 7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 8) else (if i.val < 19 then 0 else 9)) else (if i.val < 22 then (if i.val < 21 then 10 else 0) else (if i.val < 23 then 11 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12 else 0) else (if i.val < 27 then 13 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 0 else 15)))))
private def backward3 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 1 else 3) else (if j.val < 3 then 4 else 6)) else (if j.val < 6 then (if j.val < 5 then 8 else 10) else (if j.val < 7 then 13 else 15))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 17 else 19) else (if j.val < 11 then 20 else 22)) else (if j.val < 14 then (if j.val < 13 then 24 else 26) else (if j.val < 15 then 29 else 31))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 8)) i = true →
    registry.rows 6 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 8)) (backward3 j) = true ∧
    registry.rows 6 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private def conjugator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,6,3,4,1,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward4 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 10 else 0) else (if i.val < 7 then 0 else 11))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 13) else (if i.val < 11 then 12 else 0)) else (if i.val < 14 then (if i.val < 13 then 7 else 6) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 9 else 8)) else (if i.val < 22 then (if i.val < 21 then 0 else 3) else (if i.val < 23 then 2 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 4 else 0) else (if i.val < 27 then 0 else 5)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 14 else 15)))))
private def backward4 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 22 else 21)) else (if j.val < 6 then (if j.val < 5 then 24 else 27) else (if j.val < 7 then 13 else 12))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 19 else 18) else (if j.val < 11 then 4 else 7)) else (if j.val < 14 then (if j.val < 13 then 10 else 9) else (if j.val < 15 then 30 else 31))))
private theorem forward_checked4 : ∀ i,
    characters.values (binaryAssignment (4 : Fin 8)) i = true →
    registry.rows 5 (forward4 i) = permutationConjugateCode conjugator4 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked4 : ∀ j,
    characters.values (binaryAssignment (4 : Fin 8)) (backward4 j) = true ∧
    registry.rows 5 j = permutationConjugateCode conjugator4 (C.rows (backward4 j)) :=
  (by decide +kernel)

private def conjugator5 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward5 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 2 else 3) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 5) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 8) else (if i.val < 19 then 9 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 10 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 12 else 13)) else (if i.val < 30 then (if i.val < 29 then 14 else 0) else (if i.val < 31 then 0 else 15)))))
private def backward5 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 3) else (if j.val < 3 then 4 else 5)) else (if j.val < 6 then (if j.val < 5 then 8 else 9) else (if j.val < 7 then 13 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 17 else 18) else (if j.val < 11 then 22 else 23)) else (if j.val < 14 then (if j.val < 13 then 26 else 27) else (if j.val < 15 then 28 else 31))))
private theorem forward_checked5 : ∀ i,
    characters.values (binaryAssignment (5 : Fin 8)) i = true →
    registry.rows 5 (forward5 i) = permutationConjugateCode conjugator5 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked5 : ∀ j,
    characters.values (binaryAssignment (5 : Fin 8)) (backward5 j) = true ∧
    registry.rows 5 j = permutationConjugateCode conjugator5 (C.rows (backward5 j)) :=
  (by decide +kernel)

private def conjugator6 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,2,3,4,1,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,2,3,4,1,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward6 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 0) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 10 else 0) else (if i.val < 7 then 11 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 4) else (if i.val < 11 then 0 else 5)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 0 else 7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 9 else 0) else (if i.val < 19 then 8 else 0)) else (if i.val < 22 then (if i.val < 21 then 2 else 0) else (if i.val < 23 then 3 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 12) else (if i.val < 27 then 0 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 0 else 15)))))
private def backward6 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 2 else 0) else (if j.val < 3 then 20 else 22)) else (if j.val < 6 then (if j.val < 5 then 9 else 11) else (if j.val < 7 then 13 else 15))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 18 else 16) else (if j.val < 11 then 4 else 6)) else (if j.val < 14 then (if j.val < 13 then 25 else 27) else (if j.val < 15 then 29 else 31))))
private theorem forward_checked6 : ∀ i,
    characters.values (binaryAssignment (6 : Fin 8)) i = true →
    registry.rows 10 (forward6 i) = permutationConjugateCode conjugator6 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked6 : ∀ j,
    characters.values (binaryAssignment (6 : Fin 8)) (backward6 j) = true ∧
    registry.rows 10 j = permutationConjugateCode conjugator6 (C.rows (backward6 j)) :=
  (by decide +kernel)

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31)))))
private def backward7 (j : Fin 32) : Fin 32 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31)))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 8)) i = true →
    registry.rows 11 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 8)) (backward7 j) = true ∧
    registry.rows 11 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private theorem checked : ∀ bits : Fin 3 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 3 bits
  fin_cases b
  · intro _ _
    exact ⟨7,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ _
    exact ⟨7,conjugator1,
      fun i hi => ⟨forward1 i,forward_checked1 i hi⟩,
      fun j => ⟨backward1 j,backward_checked1 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (2 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨6,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩
  · intro _ _
    exact ⟨5,conjugator4,
      fun i hi => ⟨forward4 i,forward_checked4 i hi⟩,
      fun j => ⟨backward4 j,backward_checked4 j⟩⟩
  · intro _ _
    exact ⟨5,conjugator5,
      fun i hi => ⟨forward5 i,forward_checked5 i hi⟩,
      fun j => ⟨backward5 j,backward_checked5 j⟩⟩
  · intro _ _
    exact ⟨10,conjugator6,
      fun i hi => ⟨forward6 i,forward_checked6 i hi⟩,
      fun j => ⟨backward6 j,backward_checked6 j⟩⟩
  · intro _ _
    exact ⟨11,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T15.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T15.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T15

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_16, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T16
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T16.certificate
private def values (bits : Fin 2 → Bool) (i : Fin 32) : Bool :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 3 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 6 then (if i.val < 5 then (true == bits 0) else true) else (if i.val < 7 then (true == bits 0) else true))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 11 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 14 then (if i.val < 13 then true else (true == bits 0)) else (if i.val < 15 then true else (true == bits 0))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 19 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 22 then (if i.val < 21 then true else (true == bits 0)) else (if i.val < 23 then true else (true == bits 0)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 27 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 30 then (if i.val < 29 then (true == bits 0) else true) else (if i.val < 31 then (true == bits 0) else true)))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,7,6,1,4,3,2,5] : Array (Fin 8))[x.val]!
  invFun x := (#[0,3,6,5,4,7,2,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 5 else 0) else (if i.val < 3 then 4 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 3) else (if i.val < 7 then 0 else 2))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 0 else 1)) else (if i.val < 14 then (if i.val < 13 then 6 else 0) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 13) else (if i.val < 19 then 0 else 12)) else (if i.val < 22 then (if i.val < 21 then 11 else 0) else (if i.val < 23 then 10 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 8 else 0) else (if i.val < 27 then 9 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 0 else 15)))))
private def backward0 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 9 else 11) else (if j.val < 3 then 7 else 5)) else (if j.val < 6 then (if j.val < 5 then 2 else 0) else (if j.val < 7 then 12 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 24 else 26) else (if j.val < 11 then 22 else 20)) else (if j.val < 14 then (if j.val < 13 then 19 else 17) else (if j.val < 15 then 29 else 31))))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 4)) i = true →
    registry.rows 6 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 4)) (backward0 j) = true ∧
    registry.rows 6 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (by decide +kernel)

private def conjugator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward2 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 2) else (if i.val < 7 then 0 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 0) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 0) else (if i.val < 19 then 9 else 0)) else (if i.val < 22 then (if i.val < 21 then 10 else 0) else (if i.val < 23 then 11 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 12) else (if i.val < 27 then 0 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 0 else 15)))))
private def backward2 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 1 else 3) else (if j.val < 3 then 5 else 7)) else (if j.val < 6 then (if j.val < 5 then 8 else 10) else (if j.val < 7 then 12 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 18) else (if j.val < 11 then 20 else 22)) else (if j.val < 14 then (if j.val < 13 then 25 else 27) else (if j.val < 15 then 29 else 31))))
private theorem forward_checked2 : ∀ i,
    characters.values (binaryAssignment (2 : Fin 4)) i = true →
    registry.rows 6 (forward2 i) = permutationConjugateCode conjugator2 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked2 : ∀ j,
    characters.values (binaryAssignment (2 : Fin 4)) (backward2 j) = true ∧
    registry.rows 6 j = permutationConjugateCode conjugator2 (C.rows (backward2 j)) :=
  (by decide +kernel)

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31)))))
private def backward3 (j : Fin 32) : Fin 32 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31)))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 4)) i = true →
    registry.rows 12 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 4)) (backward3 j) = true ∧
    registry.rows 12 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private theorem checked : ∀ bits : Fin 2 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 2 bits
  fin_cases b
  · intro _ _
    exact ⟨6,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨6,conjugator2,
      fun i hi => ⟨forward2 i,forward_checked2 i hi⟩,
      fun j => ⟨backward2 j,backward_checked2 j⟩⟩
  · intro _ _
    exact ⟨12,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T16.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T16.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T16

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_17, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T17
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T17.certificate
private def values (bits : Fin 2 → Bool) (i : Fin 32) : Bool :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then true else (true == bits 0)) else (if i.val < 3 then true else (true == bits 0))) else (if i.val < 6 then (if i.val < 5 then (true == bits 0) else true) else (if i.val < 7 then (true == bits 0) else true))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then true else (true == bits 0)) else (if i.val < 11 then true else (true == bits 0))) else (if i.val < 14 then (if i.val < 13 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 15 then (true == bits 1) else ((true == bits 0) == bits 1))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 19 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 22 then (if i.val < 21 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 23 then (true == bits 1) else ((true == bits 0) == bits 1)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 27 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 30 then (if i.val < 29 then (true == bits 0) else true) else (if i.val < 31 then (true == bits 0) else true)))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,2,4,1,3,5,7,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,3,1,4,2,5,7,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 0) else (if i.val < 3 then 10 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 6) else (if i.val < 7 then 0 else 14))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 3 else 0) else (if i.val < 11 then 11 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 4) else (if i.val < 15 then 0 else 12)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 8 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 5) else (if i.val < 23 then 0 else 13))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 1 else 0) else (if i.val < 27 then 9 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 7) else (if i.val < 31 then 0 else 15)))))
private def backward0 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 16 else 24) else (if j.val < 3 then 0 else 8)) else (if j.val < 6 then (if j.val < 5 then 13 else 21) else (if j.val < 7 then 5 else 29))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 18 else 26) else (if j.val < 11 then 2 else 10)) else (if j.val < 14 then (if j.val < 13 then 15 else 23) else (if j.val < 15 then 7 else 31))))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 4)) i = true →
    registry.rows 6 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 4)) (backward0 j) = true ∧
    registry.rows 6 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (by decide +kernel)

private def conjugator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,6,4,1,7,5,3,2] : Array (Fin 8))[x.val]!
  invFun x := (#[0,3,7,6,2,5,1,4] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward2 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 11 else 0) else (if i.val < 3 then 3 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 6) else (if i.val < 7 then 0 else 14))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 10 else 0) else (if i.val < 11 then 2 else 0)) else (if i.val < 14 then (if i.val < 13 then 9 else 0) else (if i.val < 15 then 1 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 4) else (if i.val < 19 then 0 else 12)) else (if i.val < 22 then (if i.val < 21 then 8 else 0) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 5) else (if i.val < 27 then 0 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 7) else (if i.val < 31 then 0 else 15)))))
private def backward2 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 22 else 14) else (if j.val < 3 then 10 else 2)) else (if j.val < 6 then (if j.val < 5 then 17 else 25) else (if j.val < 7 then 5 else 29))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 20 else 12) else (if j.val < 11 then 8 else 0)) else (if j.val < 14 then (if j.val < 13 then 19 else 27) else (if j.val < 15 then 7 else 31))))
private theorem forward_checked2 : ∀ i,
    characters.values (binaryAssignment (2 : Fin 4)) i = true →
    registry.rows 10 (forward2 i) = permutationConjugateCode conjugator2 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked2 : ∀ j,
    characters.values (binaryAssignment (2 : Fin 4)) (backward2 j) = true ∧
    registry.rows 10 j = permutationConjugateCode conjugator2 (C.rows (backward2 j)) :=
  (by decide +kernel)

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31)))))
private def backward3 (j : Fin 32) : Fin 32 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31)))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 4)) i = true →
    registry.rows 13 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 4)) (backward3 j) = true ∧
    registry.rows 13 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private theorem checked : ∀ bits : Fin 2 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 2 bits
  fin_cases b
  · intro _ _
    exact ⟨6,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨10,conjugator2,
      fun i hi => ⟨forward2 i,forward_checked2 i hi⟩,
      fun j => ⟨backward2 j,backward_checked2 j⟩⟩
  · intro _ _
    exact ⟨13,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T17.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T17.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T17

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_18, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T18
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T18.certificate
private def values (bits : Fin 5 → Bool) (i : Fin 32) : Bool :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then ((true == bits 0) == bits 4) else (((true == bits 0) == bits 3) == bits 4)) else (if i.val < 3 then (true == bits 0) else ((true == bits 0) == bits 3))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 1) == bits 3) else (true == bits 1)) else (if i.val < 7 then (((true == bits 1) == bits 3) == bits 4) else ((true == bits 1) == bits 4)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ((true == bits 0) == bits 1) else (((true == bits 0) == bits 1) == bits 3)) else (if i.val < 11 then (((true == bits 0) == bits 1) == bits 4) else ((((true == bits 0) == bits 1) == bits 3) == bits 4))) else (if i.val < 14 then (if i.val < 13 then ((true == bits 2) == bits 4) else ((true == bits 2) == bits 3)) else (if i.val < 15 then (true == bits 2) else (((true == bits 2) == bits 3) == bits 4))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then (((true == bits 2) == bits 3) == bits 4) else ((true == bits 0) == bits 2)) else (if i.val < 19 then ((true == bits 2) == bits 3) else (((true == bits 0) == bits 2) == bits 4))) else (if i.val < 22 then (if i.val < 21 then ((true == bits 1) == bits 2) else (((true == bits 2) == bits 3) == bits 4)) else (if i.val < 23 then ((true == bits 2) == bits 4) else (((true == bits 1) == bits 2) == bits 3)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then (((true == bits 1) == bits 2) == bits 3) else (((true == bits 0) == bits 2) == bits 4)) else (if i.val < 27 then (((true == bits 2) == bits 3) == bits 4) else (((true == bits 0) == bits 1) == bits 2))) else (if i.val < 30 then (if i.val < 29 then ((true == bits 3) == bits 4) else (true == bits 4)) else (if i.val < 31 then (true == bits 3) else true)))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,4,2,7,5,1,3,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,2,6,1,4,7,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 2) else (if i.val < 3 then 10 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 3) else (if i.val < 7 then 11 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 6 else 0) else (if i.val < 11 then 0 else 14)) else (if i.val < 14 then (if i.val < 13 then 9 else 1) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 13 else 5)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 12 else 4))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 8 else 0) else (if i.val < 27 then 0 else 0)) else (if i.val < 30 then (if i.val < 29 then 7 else 0) else (if i.val < 31 then 0 else 15)))))
private def backward3 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 25 else 13) else (if j.val < 3 then 1 else 5)) else (if j.val < 6 then (if j.val < 5 then 23 else 19) else (if j.val < 7 then 8 else 28))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 24 else 12) else (if j.val < 11 then 2 else 6)) else (if j.val < 14 then (if j.val < 13 then 22 else 18) else (if j.val < 15 then 11 else 31))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 32)) i = true →
    registry.rows 9 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 32)) (backward3 j) = true ∧
    registry.rows 9 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,7,1,6,4,3,5,2] : Array (Fin 8))[x.val]!
  invFun x := (#[0,2,7,5,4,6,3,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 2) else (if i.val < 3 then 3 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 4) else (if i.val < 7 then 5 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 0 else 1)) else (if i.val < 14 then (if i.val < 13 then 0 else 0) else (if i.val < 15 then 7 else 6)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 11 else 10) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 13 else 12) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 9 else 8)) else (if i.val < 30 then (if i.val < 29 then 14 else 0) else (if i.val < 31 then 0 else 15)))))
private def backward7 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 8 else 11) else (if j.val < 3 then 1 else 2)) else (if j.val < 6 then (if j.val < 5 then 5 else 6) else (if j.val < 7 then 15 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 27 else 26) else (if j.val < 11 then 17 else 16)) else (if j.val < 14 then (if j.val < 13 then 21 else 20) else (if j.val < 15 then 28 else 31))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 32)) i = true →
    registry.rows 8 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 32)) (backward7 j) = true ∧
    registry.rows 8 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (by decide +kernel)

private def conjugator11 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,2,6,3,7,1,5,4] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,1,3,7,6,2,4] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward11 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 6 else 14)) else (if i.val < 6 then (if i.val < 5 then 2 else 10) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 3 else 11) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 13 else 0) else (if i.val < 15 then 0 else 5)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 12 else 0) else (if i.val < 19 then 0 else 4)) else (if i.val < 22 then (if i.val < 21 then 0 else 9) else (if i.val < 23 then 1 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 8) else (if i.val < 27 then 0 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 7 else 15)))))
private def backward11 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 26 else 22) else (if j.val < 3 then 4 else 8)) else (if j.val < 6 then (if j.val < 5 then 19 else 15) else (if j.val < 7 then 2 else 30))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 25 else 21) else (if j.val < 11 then 5 else 9)) else (if j.val < 14 then (if j.val < 13 then 16 else 12) else (if j.val < 15 then 3 else 31))))
private theorem forward_checked11 : ∀ i,
    characters.values (binaryAssignment (11 : Fin 32)) i = true →
    registry.rows 9 (forward11 i) = permutationConjugateCode conjugator11 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked11 : ∀ j,
    characters.values (binaryAssignment (11 : Fin 32)) (backward11 j) = true ∧
    registry.rows 9 j = permutationConjugateCode conjugator11 (C.rows (backward11 j)) :=
  (by decide +kernel)

private def conjugator15 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward15 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 2 else 3) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 5) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 8) else (if i.val < 19 then 9 else 0)) else (if i.val < 22 then (if i.val < 21 then 10 else 0) else (if i.val < 23 then 0 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12 else 0) else (if i.val < 27 then 0 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 14 else 15)))))
private def backward15 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 4 else 5)) else (if j.val < 6 then (if j.val < 5 then 8 else 9) else (if j.val < 7 then 13 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 17 else 18) else (if j.val < 11 then 20 else 23)) else (if j.val < 14 then (if j.val < 13 then 24 else 27) else (if j.val < 15 then 30 else 31))))
private theorem forward_checked15 : ∀ i,
    characters.values (binaryAssignment (15 : Fin 32)) i = true →
    registry.rows 8 (forward15 i) = permutationConjugateCode conjugator15 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked15 : ∀ j,
    characters.values (binaryAssignment (15 : Fin 32)) (backward15 j) = true ∧
    registry.rows 8 j = permutationConjugateCode conjugator15 (C.rows (backward15 j)) :=
  (by decide +kernel)

private def conjugator19 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,2,4,1,3,5,7,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,3,1,4,2,5,7,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward19 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 0) else (if i.val < 3 then 10 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 6) else (if i.val < 7 then 0 else 14))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 3 else 0) else (if i.val < 11 then 11 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 4) else (if i.val < 15 then 0 else 12)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 8 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 5) else (if i.val < 23 then 0 else 13))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 1 else 0) else (if i.val < 27 then 9 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 7) else (if i.val < 31 then 0 else 15)))))
private def backward19 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 16 else 24) else (if j.val < 3 then 0 else 8)) else (if j.val < 6 then (if j.val < 5 then 13 else 21) else (if j.val < 7 then 5 else 29))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 18 else 26) else (if j.val < 11 then 2 else 10)) else (if j.val < 14 then (if j.val < 13 then 15 else 23) else (if j.val < 15 then 7 else 31))))
private theorem forward_checked19 : ∀ i,
    characters.values (binaryAssignment (19 : Fin 32)) i = true →
    registry.rows 9 (forward19 i) = permutationConjugateCode conjugator19 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked19 : ∀ j,
    characters.values (binaryAssignment (19 : Fin 32)) (backward19 j) = true ∧
    registry.rows 9 j = permutationConjugateCode conjugator19 (C.rows (backward19 j)) :=
  (by decide +kernel)

private def conjugator23 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,7,4,6,3,5,2] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,7,5,3,6,4,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward23 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 0) else (if i.val < 3 then 3 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 0 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 11 else 0) else (if i.val < 15 then 10 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 7) else (if i.val < 19 then 0 else 6)) else (if i.val < 22 then (if i.val < 21 then 13 else 0) else (if i.val < 23 then 12 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 9) else (if i.val < 27 then 0 else 8)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 0 else 15)))))
private def backward23 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 5 else 7) else (if j.val < 3 then 0 else 2)) else (if j.val < 6 then (if j.val < 5 then 8 else 10) else (if j.val < 7 then 19 else 17))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 27 else 25) else (if j.val < 11 then 14 else 12)) else (if j.val < 14 then (if j.val < 13 then 22 else 20) else (if j.val < 15 then 29 else 31))))
private theorem forward_checked23 : ∀ i,
    characters.values (binaryAssignment (23 : Fin 32)) i = true →
    registry.rows 8 (forward23 i) = permutationConjugateCode conjugator23 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked23 : ∀ j,
    characters.values (binaryAssignment (23 : Fin 32)) (backward23 j) = true ∧
    registry.rows 8 j = permutationConjugateCode conjugator23 (C.rows (backward23 j)) :=
  (by decide +kernel)

private def conjugator31 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward31 (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31)))))
private def backward31 (j : Fin 32) : Fin 32 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31)))))
private theorem forward_checked31 : ∀ i,
    characters.values (binaryAssignment (31 : Fin 32)) i = true →
    registry.rows 14 (forward31 i) = permutationConjugateCode conjugator31 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked31 : ∀ j,
    characters.values (binaryAssignment (31 : Fin 32)) (backward31 j) = true ∧
    registry.rows 14 j = permutationConjugateCode conjugator31 (C.rows (backward31 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private theorem checked : ∀ bits : Fin 5 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 5 bits
  fin_cases b
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (0 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (0 : Fin 32)) i ==
        binaryAssignment (0 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (1 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (1 : Fin 32)) i ==
        binaryAssignment (1 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (2 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (2 : Fin 32)) i ==
        binaryAssignment (2 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨9,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (4 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (4 : Fin 32)) i ==
        binaryAssignment (4 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (5 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (5 : Fin 32)) i ==
        binaryAssignment (5 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (6 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (6 : Fin 32)) i ==
        binaryAssignment (6 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨8,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (8 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (8 : Fin 32)) i ==
        binaryAssignment (8 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (9 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (9 : Fin 32)) i ==
        binaryAssignment (9 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (10 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (10 : Fin 32)) i ==
        binaryAssignment (10 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨9,conjugator11,
      fun i hi => ⟨forward11 i,forward_checked11 i hi⟩,
      fun j => ⟨backward11 j,backward_checked11 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (12 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (12 : Fin 32)) i ==
        binaryAssignment (12 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (13 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (13 : Fin 32)) i ==
        binaryAssignment (13 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (14 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (14 : Fin 32)) i ==
        binaryAssignment (14 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨8,conjugator15,
      fun i hi => ⟨forward15 i,forward_checked15 i hi⟩,
      fun j => ⟨backward15 j,backward_checked15 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (16 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (16 : Fin 32)) i ==
        binaryAssignment (16 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (17 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (17 : Fin 32)) i ==
        binaryAssignment (17 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (18 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (18 : Fin 32)) i ==
        binaryAssignment (18 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨9,conjugator19,
      fun i hi => ⟨forward19 i,forward_checked19 i hi⟩,
      fun j => ⟨backward19 j,backward_checked19 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (20 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (20 : Fin 32)) i ==
        binaryAssignment (20 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (21 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (21 : Fin 32)) i ==
        binaryAssignment (21 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (22 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (22 : Fin 32)) i ==
        binaryAssignment (22 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨8,conjugator23,
      fun i hi => ⟨forward23 i,forward_checked23 i hi⟩,
      fun j => ⟨backward23 j,backward_checked23 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (24 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (24 : Fin 32)) i ==
        binaryAssignment (24 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (25 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (25 : Fin 32)) i ==
        binaryAssignment (25 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (26 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (26 : Fin 32)) i ==
        binaryAssignment (26 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (27 : Fin 32)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (28 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (28 : Fin 32)) i ==
        binaryAssignment (28 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (29 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (29 : Fin 32)) i ==
        binaryAssignment (29 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (30 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (30 : Fin 32)) i ==
        binaryAssignment (30 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨14,conjugator31,
      fun i hi => ⟨forward31 i,forward_checked31 i hi⟩,
      fun j => ⟨backward31 j,backward_checked31 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T18.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T18.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T18

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_19, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T19
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T19.certificate
private def values (bits : Fin 4 → Bool) (i : Fin 32) : Bool :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 0) else ((true == bits 0) == bits 3)) else (if i.val < 3 then (true == bits 0) else ((true == bits 0) == bits 3))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 1) == bits 3) else (true == bits 1)) else (if i.val < 7 then ((true == bits 1) == bits 3) else (true == bits 1)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ((true == bits 0) == bits 1) else ((true == bits 0) == bits 3)) else (if i.val < 11 then (true == bits 0) else ((true == bits 0) == bits 3))) else (if i.val < 14 then (if i.val < 13 then (true == bits 2) else ((true == bits 2) == bits 3)) else (if i.val < 15 then (true == bits 2) else ((true == bits 2) == bits 3))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then ((true == bits 2) == bits 3) else ((true == bits 0) == bits 2)) else (if i.val < 19 then ((true == bits 2) == bits 3) else (true == bits 2))) else (if i.val < 22 then (if i.val < 21 then ((true == bits 1) == bits 2) else (((true == bits 1) == bits 2) == bits 3)) else (if i.val < 23 then (true == bits 2) else ((true == bits 2) == bits 3)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then ((true == bits 2) == bits 3) else ((true == bits 0) == bits 2)) else (if i.val < 27 then (((true == bits 1) == bits 2) == bits 3) else (((true == bits 0) == bits 1) == bits 2))) else (if i.val < 30 then (if i.val < 29 then (true == bits 3) else true) else (if i.val < 31 then (true == bits 3) else true)))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,2,4,1,7,5,3,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,3,1,6,2,5,7,4] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 10 else 0) else (if i.val < 3 then 2 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 6) else (if i.val < 7 then 0 else 14))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 11 else 0) else (if i.val < 11 then 3 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 12) else (if i.val < 15 then 0 else 4)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 9 else 0) else (if i.val < 19 then 1 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 13) else (if i.val < 23 then 0 else 5))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 8 else 0) else (if i.val < 27 then 0 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 7) else (if i.val < 31 then 0 else 15)))))
private def backward3 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 26 else 18) else (if j.val < 3 then 2 else 10)) else (if j.val < 6 then (if j.val < 5 then 15 else 23) else (if j.val < 7 then 5 else 29))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 24 else 16) else (if j.val < 11 then 0 else 8)) else (if j.val < 14 then (if j.val < 13 then 13 else 21) else (if j.val < 15 then 7 else 31))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 16)) i = true →
    registry.rows 9 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 16)) (backward3 j) = true ∧
    registry.rows 9 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,7,4,6,3,5,2] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,7,5,3,6,4,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 0) else (if i.val < 3 then 3 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 0 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 11 else 0) else (if i.val < 15 then 10 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 7) else (if i.val < 19 then 0 else 6)) else (if i.val < 22 then (if i.val < 21 then 13 else 0) else (if i.val < 23 then 12 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 9) else (if i.val < 27 then 0 else 8)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 0 else 15)))))
private def backward7 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 5 else 7) else (if j.val < 3 then 0 else 2)) else (if j.val < 6 then (if j.val < 5 then 8 else 10) else (if j.val < 7 then 19 else 17))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 27 else 25) else (if j.val < 11 then 14 else 12)) else (if j.val < 14 then (if j.val < 13 then 22 else 20) else (if j.val < 15 then 29 else 31))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 16)) i = true →
    registry.rows 8 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 16)) (backward7 j) = true ∧
    registry.rows 8 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (by decide +kernel)

private def conjugator15 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward15 (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31)))))
private def backward15 (j : Fin 32) : Fin 32 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31)))))
private theorem forward_checked15 : ∀ i,
    characters.values (binaryAssignment (15 : Fin 16)) i = true →
    registry.rows 15 (forward15 i) = permutationConjugateCode conjugator15 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked15 : ∀ j,
    characters.values (binaryAssignment (15 : Fin 16)) (backward15 j) = true ∧
    registry.rows 15 j = permutationConjugateCode conjugator15 (C.rows (backward15 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private theorem checked : ∀ bits : Fin 4 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 4 bits
  fin_cases b
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (0 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (0 : Fin 16)) i ==
        binaryAssignment (0 : Fin 16) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (1 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (1 : Fin 16)) i ==
        binaryAssignment (1 : Fin 16) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (2 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (2 : Fin 16)) i ==
        binaryAssignment (2 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨9,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (4 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (4 : Fin 16)) i ==
        binaryAssignment (4 : Fin 16) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (5 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (5 : Fin 16)) i ==
        binaryAssignment (5 : Fin 16) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (6 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (6 : Fin 16)) i ==
        binaryAssignment (6 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨8,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (8 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (8 : Fin 16)) i ==
        binaryAssignment (8 : Fin 16) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (9 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (9 : Fin 16)) i ==
        binaryAssignment (9 : Fin 16) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (10 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (10 : Fin 16)) i ==
        binaryAssignment (10 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (11 : Fin 16)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (12 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (12 : Fin 16)) i ==
        binaryAssignment (12 : Fin 16) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (13 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (13 : Fin 16)) i ==
        binaryAssignment (13 : Fin 16) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (14 : Fin 16))
      (C.next i j) = (characters.values (binaryAssignment (14 : Fin 16)) i ==
        binaryAssignment (14 : Fin 16) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨15,conjugator15,
      fun i hi => ⟨forward15 i,forward_checked15 i hi⟩,
      fun j => ⟨backward15 j,backward_checked15 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T19.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T19.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T19

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_20, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T20
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T20.certificate
private def values (bits : Fin 2 → Bool) (i : Fin 32) : Bool :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 3 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 6 then (if i.val < 5 then true else (true == bits 0)) else (if i.val < 7 then true else (true == bits 0)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 11 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 14 then (if i.val < 13 then true else (true == bits 0)) else (if i.val < 15 then true else (true == bits 0))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 19 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 22 then (if i.val < 21 then (true == bits 0) else true) else (if i.val < 23 then (true == bits 0) else true))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 27 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 30 then (if i.val < 29 then (true == bits 0) else true) else (if i.val < 31 then (true == bits 0) else true)))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,7,6,5,4,3,2,1] : Array (Fin 8))[x.val]!
  invFun x := (#[0,7,6,5,4,3,2,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 4 else 0) else (if i.val < 3 then 5 else 0)) else (if i.val < 6 then (if i.val < 5 then 3 else 0) else (if i.val < 7 then 2 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 0) else (if i.val < 11 then 9 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 0) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 12) else (if i.val < 19 then 0 else 13)) else (if i.val < 22 then (if i.val < 21 then 0 else 11) else (if i.val < 23 then 0 else 10))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 0 else 1)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 0 else 15)))))
private def backward0 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 25 else 27) else (if j.val < 3 then 6 else 4)) else (if j.val < 6 then (if j.val < 5 then 0 else 2) else (if j.val < 7 then 12 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 10) else (if j.val < 11 then 23 else 21)) else (if j.val < 14 then (if j.val < 13 then 17 else 19) else (if j.val < 15 then 29 else 31))))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 4)) i = true →
    registry.rows 9 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 4)) (backward0 j) = true ∧
    registry.rows 9 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (by decide +kernel)

private def conjugator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward2 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 4) else (if i.val < 11 then 0 else 5)) else (if i.val < 14 then (if i.val < 13 then 6 else 0) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 0) else (if i.val < 19 then 9 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 10) else (if i.val < 23 then 0 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12 else 0) else (if i.val < 27 then 13 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 0 else 15)))))
private def backward2 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 1 else 3) else (if j.val < 3 then 4 else 6)) else (if j.val < 6 then (if j.val < 5 then 9 else 11) else (if j.val < 7 then 12 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 18) else (if j.val < 11 then 21 else 23)) else (if j.val < 14 then (if j.val < 13 then 24 else 26) else (if j.val < 15 then 29 else 31))))
private theorem forward_checked2 : ∀ i,
    characters.values (binaryAssignment (2 : Fin 4)) i = true →
    registry.rows 9 (forward2 i) = permutationConjugateCode conjugator2 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked2 : ∀ j,
    characters.values (binaryAssignment (2 : Fin 4)) (backward2 j) = true ∧
    registry.rows 9 j = permutationConjugateCode conjugator2 (C.rows (backward2 j)) :=
  (by decide +kernel)

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31)))))
private def backward3 (j : Fin 32) : Fin 32 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31)))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 4)) i = true →
    registry.rows 16 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 4)) (backward3 j) = true ∧
    registry.rows 16 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private theorem checked : ∀ bits : Fin 2 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 2 bits
  fin_cases b
  · intro _ _
    exact ⟨9,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨9,conjugator2,
      fun i hi => ⟨forward2 i,forward_checked2 i hi⟩,
      fun j => ⟨backward2 j,backward_checked2 j⟩⟩
  · intro _ _
    exact ⟨16,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T20.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T20.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T20

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_21, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T21
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T21.certificate
private def values (bits : Fin 3 → Bool) (i : Fin 32) : Bool :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 3 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 7 then (true == bits 2) else (true == bits 2)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ((true == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 11 then ((true == bits 1) == bits 2) else ((true == bits 1) == bits 2))) else (if i.val < 14 then (if i.val < 13 then true else (true == bits 0)) else (if i.val < 15 then (true == bits 0) else true)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 19 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 22 then (if i.val < 21 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 23 then (true == bits 2) else (true == bits 2)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 27 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2))) else (if i.val < 30 then (if i.val < 29 then true else (true == bits 0)) else (if i.val < 31 then (true == bits 0) else true)))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31)))))
private def backward7 (j : Fin 32) : Fin 32 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31)))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 8)) i = true →
    registry.rows 17 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 8)) (backward7 j) = true ∧
    registry.rows 17 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private theorem checked : ∀ bits : Fin 3 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 3 bits
  fin_cases b
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (0 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (0 : Fin 8)) i ==
        binaryAssignment (0 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (2 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (2 : Fin 8)) i ==
        binaryAssignment (2 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (3 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (4 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (4 : Fin 8)) i ==
        binaryAssignment (4 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (5 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (6 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (6 : Fin 8)) i ==
        binaryAssignment (6 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨17,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T21.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T21.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T21

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_22, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T22
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T22.certificate
private def values (bits : Fin 5 → Bool) (i : Fin 32) : Bool :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 0) else ((true == bits 0) == bits 3)) else (if i.val < 3 then ((true == bits 0) == bits 4) else (((true == bits 0) == bits 3) == bits 4))) else (if i.val < 6 then (if i.val < 5 then (((true == bits 1) == bits 3) == bits 4) else ((true == bits 1) == bits 4)) else (if i.val < 7 then ((true == bits 1) == bits 3) else (true == bits 1)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then ((true == bits 0) == bits 1) else ((true == bits 1) == bits 3)) else (if i.val < 11 then ((true == bits 1) == bits 4) else (((true == bits 1) == bits 3) == bits 4))) else (if i.val < 14 then (if i.val < 13 then ((true == bits 2) == bits 4) else (((true == bits 2) == bits 3) == bits 4)) else (if i.val < 15 then (true == bits 2) else ((true == bits 2) == bits 3))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then ((true == bits 2) == bits 3) else ((true == bits 0) == bits 2)) else (if i.val < 19 then (((true == bits 2) == bits 3) == bits 4) else (((true == bits 0) == bits 2) == bits 4))) else (if i.val < 22 then (if i.val < 21 then (((true == bits 1) == bits 2) == bits 3) else ((true == bits 1) == bits 2)) else (if i.val < 23 then ((((true == bits 1) == bits 2) == bits 3) == bits 4) else (((true == bits 1) == bits 2) == bits 4)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then (((true == bits 1) == bits 2) == bits 4) else ((((true == bits 1) == bits 2) == bits 3) == bits 4)) else (if i.val < 27 then (((true == bits 0) == bits 1) == bits 2) else (((true == bits 1) == bits 2) == bits 3))) else (if i.val < 30 then (if i.val < 29 then ((true == bits 3) == bits 4) else (true == bits 4)) else (if i.val < 31 then (true == bits 3) else true)))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,2,6,1,5,3,7,4] : Array (Fin 8))[x.val]!
  invFun x := (#[0,3,1,5,7,4,2,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward1 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 6 else 0) else (if i.val < 3 then 0 else 14)) else (if i.val < 6 then (if i.val < 5 then 0 else 3) else (if i.val < 7 then 11 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 2) else (if i.val < 11 then 10 else 0)) else (if i.val < 14 then (if i.val < 13 then 4 else 0) else (if i.val < 15 then 0 else 12)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 5 else 0) else (if i.val < 19 then 0 else 13)) else (if i.val < 22 then (if i.val < 21 then 0 else 1) else (if i.val < 23 then 9 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 8 else 0)) else (if i.val < 30 then (if i.val < 29 then 7 else 0) else (if i.val < 31 then 0 else 15)))))
private def backward1 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 25 else 21) else (if j.val < 3 then 9 else 5)) else (if j.val < 6 then (if j.val < 5 then 12 else 16) else (if j.val < 7 then 0 else 28))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 26 else 22) else (if j.val < 11 then 10 else 6)) else (if j.val < 14 then (if j.val < 13 then 15 else 19) else (if j.val < 15 then 3 else 31))))
private theorem forward_checked1 : ∀ i,
    characters.values (binaryAssignment (1 : Fin 32)) i = true →
    registry.rows 10 (forward1 i) = permutationConjugateCode conjugator1 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked1 : ∀ j,
    characters.values (binaryAssignment (1 : Fin 32)) (backward1 j) = true ∧
    registry.rows 10 j = permutationConjugateCode conjugator1 (C.rows (backward1 j)) :=
  (by decide +kernel)

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,2,1,5,6,3,4,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,2,1,5,6,3,4,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 4 else 0) else (if i.val < 7 then 0 else 5))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 2 else 0) else (if i.val < 11 then 0 else 3)) else (if i.val < 14 then (if i.val < 13 then 10 else 0) else (if i.val < 15 then 0 else 11)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 12 else 0) else (if i.val < 19 then 0 else 13)) else (if i.val < 22 then (if i.val < 21 then 7 else 0) else (if i.val < 23 then 0 else 6))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 9 else 0) else (if i.val < 27 then 0 else 8)) else (if i.val < 30 then (if i.val < 29 then 14 else 0) else (if i.val < 31 then 0 else 15)))))
private def backward3 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 3) else (if j.val < 3 then 8 else 11)) else (if j.val < 6 then (if j.val < 5 then 4 else 7) else (if j.val < 7 then 23 else 20))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 27 else 24) else (if j.val < 11 then 12 else 15)) else (if j.val < 14 then (if j.val < 13 then 16 else 19) else (if j.val < 15 then 28 else 31))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 32)) i = true →
    registry.rows 8 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 32)) (backward3 j) = true ∧
    registry.rows 8 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (by decide +kernel)

private def conjugator5 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,2,6,3,7,1,5,4] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,1,3,7,6,2,4] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward5 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 6 else 0) else (if i.val < 3 then 0 else 14)) else (if i.val < 6 then (if i.val < 5 then 0 else 11) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 10) else (if i.val < 11 then 2 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 9) else (if i.val < 15 then 1 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 8) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 4 else 0) else (if i.val < 23 then 0 else 12))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 5 else 0) else (if i.val < 27 then 0 else 13)) else (if i.val < 30 then (if i.val < 29 then 7 else 0) else (if i.val < 31 then 0 else 15)))))
private def backward5 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 18 else 14) else (if j.val < 3 then 10 else 6)) else (if j.val < 6 then (if j.val < 5 then 20 else 24) else (if j.val < 7 then 0 else 28))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 17 else 13) else (if j.val < 11 then 9 else 5)) else (if j.val < 14 then (if j.val < 13 then 23 else 27) else (if j.val < 15 then 3 else 31))))
private theorem forward_checked5 : ∀ i,
    characters.values (binaryAssignment (5 : Fin 32)) i = true →
    registry.rows 10 (forward5 i) = permutationConjugateCode conjugator5 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked5 : ∀ j,
    characters.values (binaryAssignment (5 : Fin 32)) (backward5 j) = true ∧
    registry.rows 10 j = permutationConjugateCode conjugator5 (C.rows (backward5 j)) :=
  (by decide +kernel)

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 0 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 0 else 5)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 8) else (if i.val < 19 then 9 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 10) else (if i.val < 23 then 11 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 12) else (if i.val < 27 then 13 else 0)) else (if i.val < 30 then (if i.val < 29 then 14 else 0) else (if i.val < 31 then 0 else 15)))))
private def backward7 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 3) else (if j.val < 3 then 4 else 7)) else (if j.val < 6 then (if j.val < 5 then 8 else 11) else (if j.val < 7 then 13 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 17 else 18) else (if j.val < 11 then 21 else 22)) else (if j.val < 14 then (if j.val < 13 then 25 else 26) else (if j.val < 15 then 28 else 31))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 32)) i = true →
    registry.rows 8 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 32)) (backward7 j) = true ∧
    registry.rows 8 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (by decide +kernel)

private def conjugator9 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,6,3,4,2,1,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,6,5,3,4,1,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward9 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 10 else 11) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 12 else 13)) else (if i.val < 14 then (if i.val < 13 then 7 else 6) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 9 else 8)) else (if i.val < 22 then (if i.val < 21 then 4 else 5) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 2 else 3)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 14 else 15)))))
private def backward9 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 26 else 27)) else (if j.val < 6 then (if j.val < 5 then 20 else 21) else (if j.val < 7 then 13 else 12))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 19 else 18) else (if j.val < 11 then 4 else 5)) else (if j.val < 14 then (if j.val < 13 then 10 else 11) else (if j.val < 15 then 30 else 31))))
private theorem forward_checked9 : ∀ i,
    characters.values (binaryAssignment (9 : Fin 32)) i = true →
    registry.rows 8 (forward9 i) = permutationConjugateCode conjugator9 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked9 : ∀ j,
    characters.values (binaryAssignment (9 : Fin 32)) (backward9 j) = true ∧
    registry.rows 8 j = permutationConjugateCode conjugator9 (C.rows (backward9 j)) :=
  (by decide +kernel)

private def conjugator11 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,5,7,3,2,6,4] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,5,4,7,2,6,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward11 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 6 else 14) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 12 else 4))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 13 else 5) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 8 else 0) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 9 else 1)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 11 else 3))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 10 else 2) else (if i.val < 27 then 0 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 7 else 15)))))
private def backward11 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 13 else 19) else (if j.val < 3 then 25 else 23)) else (if j.val < 6 then (if j.val < 5 then 7 else 9) else (if j.val < 7 then 0 else 30))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 12 else 18) else (if j.val < 11 then 24 else 22)) else (if j.val < 14 then (if j.val < 13 then 6 else 8) else (if j.val < 15 then 1 else 31))))
private theorem forward_checked11 : ∀ i,
    characters.values (binaryAssignment (11 : Fin 32)) i = true →
    registry.rows 10 (forward11 i) = permutationConjugateCode conjugator11 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked11 : ∀ j,
    characters.values (binaryAssignment (11 : Fin 32)) (backward11 j) = true ∧
    registry.rows 10 j = permutationConjugateCode conjugator11 (C.rows (backward11 j)) :=
  (by decide +kernel)

private def conjugator13 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,7,3,1,5,2,6,4] : Array (Fin 8))[x.val]!
  invFun x := (#[0,3,5,2,7,4,6,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward13 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 6 else 14) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 8 else 0) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 9 else 1)) else (if i.val < 14 then (if i.val < 13 then 0 else 0) else (if i.val < 15 then 4 else 12)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 5 else 13) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 3 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 2 else 10) else (if i.val < 27 then 0 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 7 else 15)))))
private def backward13 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 5 else 11) else (if j.val < 3 then 24 else 22)) else (if j.val < 6 then (if j.val < 5 then 14 else 16) else (if j.val < 7 then 0 else 30))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 4 else 10) else (if j.val < 11 then 25 else 23)) else (if j.val < 14 then (if j.val < 13 then 15 else 17) else (if j.val < 15 then 1 else 31))))
private theorem forward_checked13 : ∀ i,
    characters.values (binaryAssignment (13 : Fin 32)) i = true →
    registry.rows 10 (forward13 i) = permutationConjugateCode conjugator13 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked13 : ∀ j,
    characters.values (binaryAssignment (13 : Fin 32)) (backward13 j) = true ∧
    registry.rows 10 j = permutationConjugateCode conjugator13 (C.rows (backward13 j)) :=
  (by decide +kernel)

private def conjugator15 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,3,4,6,5,2,1,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,6,5,1,2,4,3,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward15 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 0) else (if i.val < 15 then 13 else 12)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 11 else 10) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 5 else 4) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 3 else 2)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 14 else 15)))))
private def backward15 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 27 else 26)) else (if j.val < 6 then (if j.val < 5 then 21 else 20) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 17 else 16)) else (if j.val < 14 then (if j.val < 13 then 15 else 14) else (if j.val < 15 then 30 else 31))))
private theorem forward_checked15 : ∀ i,
    characters.values (binaryAssignment (15 : Fin 32)) i = true →
    registry.rows 8 (forward15 i) = permutationConjugateCode conjugator15 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked15 : ∀ j,
    characters.values (binaryAssignment (15 : Fin 32)) (backward15 j) = true ∧
    registry.rows 8 j = permutationConjugateCode conjugator15 (C.rows (backward15 j)) :=
  (by decide +kernel)

private def conjugator17 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,5,2,6,3,7,4] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,3,5,7,2,4,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward17 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 6 else 0) else (if i.val < 3 then 14 else 0)) else (if i.val < 6 then (if i.val < 5 then 4 else 0) else (if i.val < 7 then 12 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 5) else (if i.val < 11 then 0 else 13)) else (if i.val < 14 then (if i.val < 13 then 0 else 3) else (if i.val < 15 then 0 else 11)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 2 else 0) else (if i.val < 19 then 10 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 1) else (if i.val < 23 then 0 else 9))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 8 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 7) else (if i.val < 31 then 0 else 15)))))
private def backward17 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 24 else 21) else (if j.val < 3 then 16 else 13)) else (if j.val < 6 then (if j.val < 5 then 4 else 9) else (if j.val < 7 then 0 else 29))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 26 else 23) else (if j.val < 11 then 18 else 15)) else (if j.val < 14 then (if j.val < 13 then 6 else 11) else (if j.val < 15 then 2 else 31))))
private theorem forward_checked17 : ∀ i,
    characters.values (binaryAssignment (17 : Fin 32)) i = true →
    registry.rows 10 (forward17 i) = permutationConjugateCode conjugator17 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked17 : ∀ j,
    characters.values (binaryAssignment (17 : Fin 32)) (backward17 j) = true ∧
    registry.rows 10 j = permutationConjugateCode conjugator17 (C.rows (backward17 j)) :=
  (by decide +kernel)

private def conjugator19 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,3,7,2,6,1,5,4] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,3,1,7,6,4,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward19 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 6 else 0) else (if i.val < 3 then 14 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 9) else (if i.val < 7 then 0 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 0) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 11) else (if i.val < 15 then 0 else 3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 10 else 0) else (if i.val < 19 then 2 else 0)) else (if i.val < 22 then (if i.val < 21 then 4 else 0) else (if i.val < 23 then 12 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 5) else (if i.val < 27 then 0 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 7) else (if i.val < 31 then 0 else 15)))))
private def backward19 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 10 else 7) else (if j.val < 3 then 18 else 15)) else (if j.val < 6 then (if j.val < 5 then 20 else 25) else (if j.val < 7 then 0 else 29))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 5) else (if j.val < 11 then 16 else 13)) else (if j.val < 14 then (if j.val < 13 then 22 else 27) else (if j.val < 15 then 2 else 31))))
private theorem forward_checked19 : ∀ i,
    characters.values (binaryAssignment (19 : Fin 32)) i = true →
    registry.rows 10 (forward19 i) = permutationConjugateCode conjugator19 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked19 : ∀ j,
    characters.values (binaryAssignment (19 : Fin 32)) (backward19 j) = true ∧
    registry.rows 10 j = permutationConjugateCode conjugator19 (C.rows (backward19 j)) :=
  (by decide +kernel)

private def conjugator21 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,6,2,1,3,4,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,4,3,5,6,1,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward21 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 10 else 0) else (if i.val < 7 then 11 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 12) else (if i.val < 11 then 0 else 13)) else (if i.val < 14 then (if i.val < 13 then 4 else 0) else (if i.val < 15 then 5 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 2) else (if i.val < 19 then 0 else 3)) else (if i.val < 22 then (if i.val < 21 then 7 else 0) else (if i.val < 23 then 6 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 9) else (if i.val < 27 then 0 else 8)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 0 else 15)))))
private def backward21 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 2) else (if j.val < 3 then 17 else 19)) else (if j.val < 6 then (if j.val < 5 then 12 else 14) else (if j.val < 7 then 22 else 20))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 27 else 25) else (if j.val < 11 then 4 else 6)) else (if j.val < 14 then (if j.val < 13 then 9 else 11) else (if j.val < 15 then 29 else 31))))
private theorem forward_checked21 : ∀ i,
    characters.values (binaryAssignment (21 : Fin 32)) i = true →
    registry.rows 8 (forward21 i) = permutationConjugateCode conjugator21 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked21 : ∀ j,
    characters.values (binaryAssignment (21 : Fin 32)) (backward21 j) = true ∧
    registry.rows 8 j = permutationConjugateCode conjugator21 (C.rows (backward21 j)) :=
  (by decide +kernel)

private def conjugator23 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,6,1,2,3,4,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,3,4,5,6,1,2,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward23 (i : Fin 32) : Fin 16 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 11) else (if i.val < 7 then 0 else 10))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 13 else 0) else (if i.val < 11 then 12 else 0)) else (if i.val < 14 then (if i.val < 13 then 2 else 0) else (if i.val < 15 then 3 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 4) else (if i.val < 19 then 0 else 5)) else (if i.val < 22 then (if i.val < 21 then 0 else 7) else (if i.val < 23 then 0 else 6))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 9 else 0) else (if i.val < 27 then 8 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 0 else 15)))))
private def backward23 (j : Fin 16) : Fin 32 :=
  (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 2) else (if j.val < 3 then 12 else 14)) else (if j.val < 6 then (if j.val < 5 then 17 else 19) else (if j.val < 7 then 23 else 21))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 26 else 24) else (if j.val < 11 then 7 else 5)) else (if j.val < 14 then (if j.val < 13 then 10 else 8) else (if j.val < 15 then 29 else 31))))
private theorem forward_checked23 : ∀ i,
    characters.values (binaryAssignment (23 : Fin 32)) i = true →
    registry.rows 8 (forward23 i) = permutationConjugateCode conjugator23 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked23 : ∀ j,
    characters.values (binaryAssignment (23 : Fin 32)) (backward23 j) = true ∧
    registry.rows 8 j = permutationConjugateCode conjugator23 (C.rows (backward23 j)) :=
  (by decide +kernel)

private def conjugator31 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward31 (i : Fin 32) : Fin 32 :=
  (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31)))))
private def backward31 (j : Fin 32) : Fin 32 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31)))))
private theorem forward_checked31 : ∀ i,
    characters.values (binaryAssignment (31 : Fin 32)) i = true →
    registry.rows 18 (forward31 i) = permutationConjugateCode conjugator31 (C.rows i) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))
private theorem backward_checked31 : ∀ j,
    characters.values (binaryAssignment (31 : Fin 32)) (backward31 j) = true ∧
    registry.rows 18 j = permutationConjugateCode conjugator31 (C.rows (backward31 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private theorem checked : ∀ bits : Fin 5 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 5 bits
  fin_cases b
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (0 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (0 : Fin 32)) i ==
        binaryAssignment (0 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨10,conjugator1,
      fun i hi => ⟨forward1 i,forward_checked1 i hi⟩,
      fun j => ⟨backward1 j,backward_checked1 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (2 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (2 : Fin 32)) i ==
        binaryAssignment (2 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨8,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (4 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (4 : Fin 32)) i ==
        binaryAssignment (4 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨10,conjugator5,
      fun i hi => ⟨forward5 i,forward_checked5 i hi⟩,
      fun j => ⟨backward5 j,backward_checked5 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (6 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (6 : Fin 32)) i ==
        binaryAssignment (6 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨8,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (8 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (8 : Fin 32)) i ==
        binaryAssignment (8 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨8,conjugator9,
      fun i hi => ⟨forward9 i,forward_checked9 i hi⟩,
      fun j => ⟨backward9 j,backward_checked9 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (10 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (10 : Fin 32)) i ==
        binaryAssignment (10 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨10,conjugator11,
      fun i hi => ⟨forward11 i,forward_checked11 i hi⟩,
      fun j => ⟨backward11 j,backward_checked11 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (12 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (12 : Fin 32)) i ==
        binaryAssignment (12 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨10,conjugator13,
      fun i hi => ⟨forward13 i,forward_checked13 i hi⟩,
      fun j => ⟨backward13 j,backward_checked13 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (14 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (14 : Fin 32)) i ==
        binaryAssignment (14 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨8,conjugator15,
      fun i hi => ⟨forward15 i,forward_checked15 i hi⟩,
      fun j => ⟨backward15 j,backward_checked15 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (16 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (16 : Fin 32)) i ==
        binaryAssignment (16 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨10,conjugator17,
      fun i hi => ⟨forward17 i,forward_checked17 i hi⟩,
      fun j => ⟨backward17 j,backward_checked17 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (18 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (18 : Fin 32)) i ==
        binaryAssignment (18 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨10,conjugator19,
      fun i hi => ⟨forward19 i,forward_checked19 i hi⟩,
      fun j => ⟨backward19 j,backward_checked19 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (20 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (20 : Fin 32)) i ==
        binaryAssignment (20 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨8,conjugator21,
      fun i hi => ⟨forward21 i,forward_checked21 i hi⟩,
      fun j => ⟨backward21 j,backward_checked21 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (22 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (22 : Fin 32)) i ==
        binaryAssignment (22 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨8,conjugator23,
      fun i hi => ⟨forward23 i,forward_checked23 i hi⟩,
      fun j => ⟨backward23 j,backward_checked23 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (24 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (24 : Fin 32)) i ==
        binaryAssignment (24 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (25 : Fin 32)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (26 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (26 : Fin 32)) i ==
        binaryAssignment (26 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (27 : Fin 32)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (28 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (28 : Fin 32)) i ==
        binaryAssignment (28 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (29 : Fin 32)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (30 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (30 : Fin 32)) i ==
        binaryAssignment (30 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨18,conjugator31,
      fun i hi => ⟨forward31 i,forward_checked31 i hi⟩,
      fun j => ⟨backward31 j,backward_checked31 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T22.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T22

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_26, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T26
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T26.certificate
private def values (bits : Fin 3 → Bool) (i : Fin 64) : Bool :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then ((true == bits 0) == bits 2) else (((true == bits 0) == bits 1) == bits 2)) else (if i.val < 3 then ((true == bits 0) == bits 1) else (true == bits 0))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 0) == bits 2) else (((true == bits 0) == bits 1) == bits 2)) else (if i.val < 7 then ((true == bits 0) == bits 1) else (true == bits 0)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then (true == bits 1) else true) else (if i.val < 11 then (true == bits 2) else ((true == bits 1) == bits 2))) else (if i.val < 14 then (if i.val < 13 then (true == bits 1) else true) else (if i.val < 15 then (true == bits 2) else ((true == bits 1) == bits 2))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then (true == bits 0) else ((true == bits 0) == bits 1)) else (if i.val < 19 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 0) == bits 2))) else (if i.val < 22 then (if i.val < 21 then (true == bits 0) else ((true == bits 0) == bits 1)) else (if i.val < 23 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 0) == bits 2)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then ((true == bits 1) == bits 2) else (true == bits 2)) else (if i.val < 27 then true else (true == bits 1))) else (if i.val < 30 then (if i.val < 29 then ((true == bits 1) == bits 2) else (true == bits 2)) else (if i.val < 31 then true else (true == bits 1)))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 35 then (true == bits 0) else ((true == bits 0) == bits 1))) else (if i.val < 38 then (if i.val < 37 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 39 then (true == bits 0) else ((true == bits 0) == bits 1)))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then true else (true == bits 1)) else (if i.val < 43 then ((true == bits 1) == bits 2) else (true == bits 2))) else (if i.val < 46 then (if i.val < 45 then true else (true == bits 1)) else (if i.val < 47 then ((true == bits 1) == bits 2) else (true == bits 2))))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then ((true == bits 0) == bits 1) else (true == bits 0)) else (if i.val < 51 then ((true == bits 0) == bits 2) else (((true == bits 0) == bits 1) == bits 2))) else (if i.val < 54 then (if i.val < 53 then ((true == bits 0) == bits 1) else (true == bits 0)) else (if i.val < 55 then ((true == bits 0) == bits 2) else (((true == bits 0) == bits 1) == bits 2)))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then (true == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 59 then (true == bits 1) else true)) else (if i.val < 62 then (if i.val < 61 then (true == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 63 then (true == bits 1) else true))))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,4,1,3,2,6,7,5] : Array (Fin 8))[x.val]!
  invFun x := (#[0,2,4,3,1,7,5,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 17 else 0) else (if i.val < 3 then 13 else 0)) else (if i.val < 6 then (if i.val < 5 then 25 else 0) else (if i.val < 7 then 21 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 2) else (if i.val < 11 then 0 else 6)) else (if i.val < 14 then (if i.val < 13 then 0 else 10) else (if i.val < 15 then 0 else 30)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 18) else (if i.val < 19 then 0 else 14)) else (if i.val < 22 then (if i.val < 21 then 0 else 26) else (if i.val < 23 then 0 else 22))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 1 else 0) else (if i.val < 27 then 5 else 0)) else (if i.val < 30 then (if i.val < 29 then 9 else 0) else (if i.val < 31 then 29 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 19) else (if i.val < 35 then 0 else 15)) else (if i.val < 38 then (if i.val < 37 then 0 else 27) else (if i.val < 39 then 0 else 23))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 0) else (if i.val < 43 then 4 else 0)) else (if i.val < 46 then (if i.val < 45 then 8 else 0) else (if i.val < 47 then 28 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 16 else 0) else (if i.val < 51 then 12 else 0)) else (if i.val < 54 then (if i.val < 53 then 24 else 0) else (if i.val < 55 then 20 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 3) else (if i.val < 59 then 0 else 7)) else (if i.val < 62 then (if i.val < 61 then 0 else 11) else (if i.val < 63 then 0 else 31))))))
private def backward0 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 40 else 24) else (if j.val < 3 then 9 else 57)) else (if j.val < 6 then (if j.val < 5 then 42 else 26) else (if j.val < 7 then 11 else 59))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 44 else 28) else (if j.val < 11 then 13 else 61)) else (if j.val < 14 then (if j.val < 13 then 50 else 2) else (if j.val < 15 then 19 else 35)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 48 else 0) else (if j.val < 19 then 17 else 33)) else (if j.val < 22 then (if j.val < 21 then 54 else 6) else (if j.val < 23 then 23 else 39))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 52 else 4) else (if j.val < 27 then 21 else 37)) else (if j.val < 30 then (if j.val < 29 then 46 else 30) else (if j.val < 31 then 15 else 63)))))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 8)) i = true →
    registry.rows 13 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 8)) (backward0 j) = true ∧
    registry.rows 13 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,3,1,4,2,5,7,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,2,4,1,3,5,7,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward1 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 12) else (if i.val < 3 then 0 else 16)) else (if i.val < 6 then (if i.val < 5 then 0 else 20) else (if i.val < 7 then 0 else 24))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 0 else 4)) else (if i.val < 14 then (if i.val < 13 then 0 else 8) else (if i.val < 15 then 0 else 28)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 13 else 0) else (if i.val < 19 then 17 else 0)) else (if i.val < 22 then (if i.val < 21 then 21 else 0) else (if i.val < 23 then 25 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 1 else 0) else (if i.val < 27 then 5 else 0)) else (if i.val < 30 then (if i.val < 29 then 9 else 0) else (if i.val < 31 then 29 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 14 else 0) else (if i.val < 35 then 18 else 0)) else (if i.val < 38 then (if i.val < 37 then 22 else 0) else (if i.val < 39 then 26 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 2 else 0) else (if i.val < 43 then 6 else 0)) else (if i.val < 46 then (if i.val < 45 then 10 else 0) else (if i.val < 47 then 30 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 15) else (if i.val < 51 then 0 else 19)) else (if i.val < 54 then (if i.val < 53 then 0 else 23) else (if i.val < 55 then 0 else 27))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 3) else (if i.val < 59 then 0 else 7)) else (if i.val < 62 then (if i.val < 61 then 0 else 11) else (if i.val < 63 then 0 else 31))))))
private def backward1 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 9 else 24) else (if j.val < 3 then 40 else 57)) else (if j.val < 6 then (if j.val < 5 then 11 else 26) else (if j.val < 7 then 42 else 59))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 13 else 28) else (if j.val < 11 then 44 else 61)) else (if j.val < 14 then (if j.val < 13 then 1 else 16) else (if j.val < 15 then 32 else 49)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 3 else 18) else (if j.val < 19 then 34 else 51)) else (if j.val < 22 then (if j.val < 21 then 5 else 20) else (if j.val < 23 then 36 else 53))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 7 else 22) else (if j.val < 27 then 38 else 55)) else (if j.val < 30 then (if j.val < 29 then 15 else 30) else (if j.val < 31 then 46 else 63)))))
private theorem forward_checked1 : ∀ i,
    characters.values (binaryAssignment (1 : Fin 8)) i = true →
    registry.rows 13 (forward1 i) = permutationConjugateCode conjugator1 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked1 : ∀ j,
    characters.values (binaryAssignment (1 : Fin 8)) (backward1 j) = true ∧
    registry.rows 13 j = permutationConjugateCode conjugator1 (C.rows (backward1 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,3,5,7,2,4,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,5,2,6,3,7,4] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward2 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 20 else 24) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 25 else 21) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 12 else 16) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 17 else 13) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 4 else 8)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 9 else 5))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 0 else 28)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 29 else 1))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 26 else 22) else (if i.val < 35 then 0 else 0)) else (if i.val < 38 then (if i.val < 37 then 23 else 27) else (if i.val < 39 then 0 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 18 else 14) else (if i.val < 43 then 0 else 0)) else (if i.val < 46 then (if i.val < 45 then 15 else 19) else (if i.val < 47 then 0 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 0) else (if i.val < 51 then 10 else 6)) else (if i.val < 54 then (if i.val < 53 then 0 else 0) else (if i.val < 55 then 7 else 11))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 0) else (if i.val < 59 then 30 else 2)) else (if i.val < 62 then (if i.val < 61 then 0 else 0) else (if i.val < 63 then 3 else 31))))))
private def backward2 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 26 else 31) else (if j.val < 3 then 59 else 62)) else (if j.val < 6 then (if j.val < 5 then 18 else 23) else (if j.val < 7 then 51 else 54))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 19 else 22) else (if j.val < 11 then 50 else 55)) else (if j.val < 14 then (if j.val < 13 then 8 else 13) else (if j.val < 15 then 41 else 44)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 9 else 12) else (if j.val < 19 then 40 else 45)) else (if j.val < 22 then (if j.val < 21 then 0 else 5) else (if j.val < 23 then 33 else 36))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 1 else 4) else (if j.val < 27 then 32 else 37)) else (if j.val < 30 then (if j.val < 29 then 27 else 30) else (if j.val < 31 then 58 else 63)))))
private theorem forward_checked2 : ∀ i,
    characters.values (binaryAssignment (2 : Fin 8)) i = true →
    registry.rows 18 (forward2 i) = permutationConjugateCode conjugator2 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked2 : ∀ j,
    characters.values (binaryAssignment (2 : Fin 8)) (backward2 j) = true ∧
    registry.rows 18 j = permutationConjugateCode conjugator2 (C.rows (backward2 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 2 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 5) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 7) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 9) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 10 else 11) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 12 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 14 else 15))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 0) else (if i.val < 35 then 16 else 17)) else (if i.val < 38 then (if i.val < 37 then 0 else 0) else (if i.val < 39 then 18 else 19))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 20 else 21) else (if i.val < 43 then 0 else 0)) else (if i.val < 46 then (if i.val < 45 then 22 else 23) else (if i.val < 47 then 0 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 24 else 25) else (if i.val < 51 then 0 else 0)) else (if i.val < 54 then (if i.val < 53 then 26 else 27) else (if i.val < 55 then 0 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 0) else (if i.val < 59 then 28 else 29)) else (if i.val < 62 then (if i.val < 61 then 0 else 0) else (if i.val < 63 then 30 else 31))))))
private def backward3 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 6 else 7)) else (if j.val < 6 then (if j.val < 5 then 8 else 9) else (if j.val < 7 then 12 else 13))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 17) else (if j.val < 11 then 20 else 21)) else (if j.val < 14 then (if j.val < 13 then 26 else 27) else (if j.val < 15 then 30 else 31)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 34 else 35) else (if j.val < 19 then 38 else 39)) else (if j.val < 22 then (if j.val < 21 then 40 else 41) else (if j.val < 23 then 44 else 45))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 48 else 49) else (if j.val < 27 then 52 else 53)) else (if j.val < 30 then (if j.val < 29 then 58 else 59) else (if j.val < 31 then 62 else 63)))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 8)) i = true →
    registry.rows 12 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 8)) (backward3 j) = true ∧
    registry.rows 12 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,7,6,1,4,3,2,5] : Array (Fin 8))[x.val]!
  invFun x := (#[0,3,6,5,4,7,2,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward4 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 25) else (if i.val < 3 then 10 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 27) else (if i.val < 7 then 8 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 6) else (if i.val < 11 then 21 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 4) else (if i.val < 15 then 23 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 1) else (if i.val < 19 then 18 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 3) else (if i.val < 23 then 16 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 30) else (if i.val < 27 then 13 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 28) else (if i.val < 31 then 15 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 9 else 0) else (if i.val < 35 then 0 else 26)) else (if i.val < 38 then (if i.val < 37 then 11 else 0) else (if i.val < 39 then 0 else 24))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 22 else 0) else (if i.val < 43 then 0 else 5)) else (if i.val < 46 then (if i.val < 45 then 20 else 0) else (if i.val < 47 then 0 else 7)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 17 else 0) else (if i.val < 51 then 0 else 2)) else (if i.val < 54 then (if i.val < 53 then 19 else 0) else (if i.val < 55 then 0 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 14 else 0) else (if i.val < 59 then 0 else 29)) else (if i.val < 62 then (if i.val < 61 then 12 else 0) else (if i.val < 63 then 0 else 31))))))
private def backward4 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 55 else 17) else (if j.val < 3 then 51 else 21)) else (if j.val < 6 then (if j.val < 5 then 13 else 43) else (if j.val < 7 then 9 else 47))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 6 else 32) else (if j.val < 11 then 2 else 36)) else (if j.val < 14 then (if j.val < 13 then 60 else 26) else (if j.val < 15 then 56 else 30)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 22 else 48) else (if j.val < 19 then 18 else 52)) else (if j.val < 22 then (if j.val < 21 then 44 else 10) else (if j.val < 23 then 40 else 14))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 39 else 1) else (if j.val < 27 then 35 else 5)) else (if j.val < 30 then (if j.val < 29 then 29 else 59) else (if j.val < 31 then 25 else 63)))))
private theorem forward_checked4 : ∀ i,
    characters.values (binaryAssignment (4 : Fin 8)) i = true →
    registry.rows 11 (forward4 i) = permutationConjugateCode conjugator4 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked4 : ∀ j,
    characters.values (binaryAssignment (4 : Fin 8)) (backward4 j) = true ∧
    registry.rows 11 j = permutationConjugateCode conjugator4 (C.rows (backward4 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator5 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward5 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 0 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 4) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 0) else (if i.val < 19 then 0 else 9)) else (if i.val < 22 then (if i.val < 21 then 10 else 0) else (if i.val < 23 then 0 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 12) else (if i.val < 27 then 13 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 15 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 16) else (if i.val < 35 then 17 else 0)) else (if i.val < 38 then (if i.val < 37 then 0 else 18) else (if i.val < 39 then 19 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 20 else 0) else (if i.val < 43 then 0 else 21)) else (if i.val < 46 then (if i.val < 45 then 22 else 0) else (if i.val < 47 then 0 else 23)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 24) else (if i.val < 51 then 25 else 0)) else (if i.val < 54 then (if i.val < 53 then 0 else 26) else (if i.val < 55 then 27 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 28 else 0) else (if i.val < 59 then 0 else 29)) else (if i.val < 62 then (if i.val < 61 then 30 else 0) else (if i.val < 63 then 0 else 31))))))
private def backward5 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 3) else (if j.val < 3 then 4 else 7)) else (if j.val < 6 then (if j.val < 5 then 9 else 10) else (if j.val < 7 then 13 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 19) else (if j.val < 11 then 20 else 23)) else (if j.val < 14 then (if j.val < 13 then 25 else 26) else (if j.val < 15 then 29 else 30)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 33 else 34) else (if j.val < 19 then 37 else 38)) else (if j.val < 22 then (if j.val < 21 then 40 else 43) else (if j.val < 23 then 44 else 47))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 49 else 50) else (if j.val < 27 then 53 else 54)) else (if j.val < 30 then (if j.val < 29 then 56 else 59) else (if j.val < 31 then 60 else 63)))))
private theorem forward_checked5 : ∀ i,
    characters.values (binaryAssignment (5 : Fin 8)) i = true →
    registry.rows 11 (forward5 i) = permutationConjugateCode conjugator5 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked5 : ∀ j,
    characters.values (binaryAssignment (5 : Fin 8)) (backward5 j) = true ∧
    registry.rows 11 j = permutationConjugateCode conjugator5 (C.rows (backward5 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 32 else 33) else (if i.val < 35 then 34 else 35)) else (if i.val < 38 then (if i.val < 37 then 36 else 37) else (if i.val < 39 then 38 else 39))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 40 else 41) else (if i.val < 43 then 42 else 43)) else (if i.val < 46 then (if i.val < 45 then 44 else 45) else (if i.val < 47 then 46 else 47)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 48 else 49) else (if i.val < 51 then 50 else 51)) else (if i.val < 54 then (if i.val < 53 then 52 else 53) else (if i.val < 55 then 54 else 55))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 56 else 57) else (if i.val < 59 then 58 else 59)) else (if i.val < 62 then (if i.val < 61 then 60 else 61) else (if i.val < 63 then 62 else 63))))))
private def backward7 (j : Fin 64) : Fin 64 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 32 else 33) else (if j.val < 35 then 34 else 35)) else (if j.val < 38 then (if j.val < 37 then 36 else 37) else (if j.val < 39 then 38 else 39))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 40 else 41) else (if j.val < 43 then 42 else 43)) else (if j.val < 46 then (if j.val < 45 then 44 else 45) else (if j.val < 47 then 46 else 47)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 48 else 49) else (if j.val < 51 then 50 else 51)) else (if j.val < 54 then (if j.val < 53 then 52 else 53) else (if j.val < 55 then 54 else 55))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 56 else 57) else (if j.val < 59 then 58 else 59)) else (if j.val < 62 then (if j.val < 61 then 60 else 61) else (if j.val < 63 then 62 else 63))))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 8)) i = true →
    registry.rows 19 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 8)) (backward7 j) = true ∧
    registry.rows 19 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem checked : ∀ bits : Fin 3 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 3 bits
  fin_cases b
  · intro _ _
    exact ⟨13,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ _
    exact ⟨13,conjugator1,
      fun i hi => ⟨forward1 i,forward_checked1 i hi⟩,
      fun j => ⟨backward1 j,backward_checked1 j⟩⟩
  · intro _ _
    exact ⟨18,conjugator2,
      fun i hi => ⟨forward2 i,forward_checked2 i hi⟩,
      fun j => ⟨backward2 j,backward_checked2 j⟩⟩
  · intro _ _
    exact ⟨12,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩
  · intro _ _
    exact ⟨11,conjugator4,
      fun i hi => ⟨forward4 i,forward_checked4 i hi⟩,
      fun j => ⟨backward4 j,backward_checked4 j⟩⟩
  · intro _ _
    exact ⟨11,conjugator5,
      fun i hi => ⟨forward5 i,forward_checked5 i hi⟩,
      fun j => ⟨backward5 j,backward_checked5 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (6 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨19,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T26.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T26.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T26

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_27, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T27
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T27.certificate
private def values (bits : Fin 2 → Bool) (i : Fin 64) : Bool :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 3 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 7 then (true == bits 1) else ((true == bits 0) == bits 1)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then true else (true == bits 0)) else (if i.val < 11 then (true == bits 0) else true)) else (if i.val < 14 then (if i.val < 13 then (true == bits 0) else true) else (if i.val < 15 then true else (true == bits 0))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 19 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 22 then (if i.val < 21 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 23 then (true == bits 1) else ((true == bits 0) == bits 1)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then true else (true == bits 0)) else (if i.val < 27 then (true == bits 0) else true)) else (if i.val < 30 then (if i.val < 29 then (true == bits 0) else true) else (if i.val < 31 then true else (true == bits 0)))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 35 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 38 then (if i.val < 37 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 39 then ((true == bits 0) == bits 1) else (true == bits 1)))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then (true == bits 0) else true) else (if i.val < 43 then true else (true == bits 0))) else (if i.val < 46 then (if i.val < 45 then true else (true == bits 0)) else (if i.val < 47 then (true == bits 0) else true)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 51 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 54 then (if i.val < 53 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 55 then ((true == bits 0) == bits 1) else (true == bits 1)))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then (true == bits 0) else true) else (if i.val < 59 then true else (true == bits 0))) else (if i.val < 62 then (if i.val < 61 then true else (true == bits 0)) else (if i.val < 63 then (true == bits 0) else true))))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 0 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 0 else 5)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 8) else (if i.val < 19 then 9 else 0)) else (if i.val < 22 then (if i.val < 21 then 10 else 0) else (if i.val < 23 then 0 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12 else 0) else (if i.val < 27 then 0 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 15 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 16 else 0) else (if i.val < 35 then 0 else 17)) else (if i.val < 38 then (if i.val < 37 then 0 else 18) else (if i.val < 39 then 19 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 20) else (if i.val < 43 then 21 else 0)) else (if i.val < 46 then (if i.val < 45 then 22 else 0) else (if i.val < 47 then 0 else 23)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 24 else 0) else (if i.val < 51 then 0 else 25)) else (if i.val < 54 then (if i.val < 53 then 0 else 26) else (if i.val < 55 then 27 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 28) else (if i.val < 59 then 29 else 0)) else (if i.val < 62 then (if i.val < 61 then 30 else 0) else (if i.val < 63 then 0 else 31))))))
private def backward0 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 1 else 2) else (if j.val < 3 then 4 else 7)) else (if j.val < 6 then (if j.val < 5 then 8 else 11) else (if j.val < 7 then 13 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 17 else 18) else (if j.val < 11 then 20 else 23)) else (if j.val < 14 then (if j.val < 13 then 24 else 27) else (if j.val < 15 then 29 else 30)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 32 else 35) else (if j.val < 19 then 37 else 38)) else (if j.val < 22 then (if j.val < 21 then 41 else 42) else (if j.val < 23 then 44 else 47))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 48 else 51) else (if j.val < 27 then 53 else 54)) else (if j.val < 30 then (if j.val < 29 then 57 else 58) else (if j.val < 31 then 60 else 63)))))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 4)) i = true →
    registry.rows 12 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 4)) (backward0 j) = true ∧
    registry.rows 12 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward2 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 2) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 0 else 5)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 0) else (if i.val < 19 then 0 else 9)) else (if i.val < 22 then (if i.val < 21 then 0 else 10) else (if i.val < 23 then 11 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12 else 0) else (if i.val < 27 then 0 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 15 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 16) else (if i.val < 35 then 17 else 0)) else (if i.val < 38 then (if i.val < 37 then 18 else 0) else (if i.val < 39 then 0 else 19))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 20) else (if i.val < 43 then 21 else 0)) else (if i.val < 46 then (if i.val < 45 then 22 else 0) else (if i.val < 47 then 0 else 23)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 24) else (if i.val < 51 then 25 else 0)) else (if i.val < 54 then (if i.val < 53 then 26 else 0) else (if i.val < 55 then 0 else 27))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 28) else (if i.val < 59 then 29 else 0)) else (if i.val < 62 then (if i.val < 61 then 30 else 0) else (if i.val < 63 then 0 else 31))))))
private def backward2 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 3) else (if j.val < 3 then 5 else 6)) else (if j.val < 6 then (if j.val < 5 then 8 else 11) else (if j.val < 7 then 13 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 19) else (if j.val < 11 then 21 else 22)) else (if j.val < 14 then (if j.val < 13 then 24 else 27) else (if j.val < 15 then 29 else 30)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 33 else 34) else (if j.val < 19 then 36 else 39)) else (if j.val < 22 then (if j.val < 21 then 41 else 42) else (if j.val < 23 then 44 else 47))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 49 else 50) else (if j.val < 27 then 52 else 55)) else (if j.val < 30 then (if j.val < 29 then 57 else 58) else (if j.val < 31 then 60 else 63)))))
private theorem forward_checked2 : ∀ i,
    characters.values (binaryAssignment (2 : Fin 4)) i = true →
    registry.rows 16 (forward2 i) = permutationConjugateCode conjugator2 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked2 : ∀ j,
    characters.values (binaryAssignment (2 : Fin 4)) (backward2 j) = true ∧
    registry.rows 16 j = permutationConjugateCode conjugator2 (C.rows (backward2 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 32 else 33) else (if i.val < 35 then 34 else 35)) else (if i.val < 38 then (if i.val < 37 then 36 else 37) else (if i.val < 39 then 38 else 39))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 40 else 41) else (if i.val < 43 then 42 else 43)) else (if i.val < 46 then (if i.val < 45 then 44 else 45) else (if i.val < 47 then 46 else 47)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 48 else 49) else (if i.val < 51 then 50 else 51)) else (if i.val < 54 then (if i.val < 53 then 52 else 53) else (if i.val < 55 then 54 else 55))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 56 else 57) else (if i.val < 59 then 58 else 59)) else (if i.val < 62 then (if i.val < 61 then 60 else 61) else (if i.val < 63 then 62 else 63))))))
private def backward3 (j : Fin 64) : Fin 64 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 32 else 33) else (if j.val < 35 then 34 else 35)) else (if j.val < 38 then (if j.val < 37 then 36 else 37) else (if j.val < 39 then 38 else 39))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 40 else 41) else (if j.val < 43 then 42 else 43)) else (if j.val < 46 then (if j.val < 45 then 44 else 45) else (if j.val < 47 then 46 else 47)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 48 else 49) else (if j.val < 51 then 50 else 51)) else (if j.val < 54 then (if j.val < 53 then 52 else 53) else (if j.val < 55 then 54 else 55))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 56 else 57) else (if j.val < 59 then 58 else 59)) else (if j.val < 62 then (if j.val < 61 then 60 else 61) else (if j.val < 63 then 62 else 63))))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 4)) i = true →
    registry.rows 20 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 4)) (backward3 j) = true ∧
    registry.rows 20 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem checked : ∀ bits : Fin 2 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 2 bits
  fin_cases b
  · intro _ _
    exact ⟨12,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 4)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨16,conjugator2,
      fun i hi => ⟨forward2 i,forward_checked2 i hi⟩,
      fun j => ⟨backward2 j,backward_checked2 j⟩⟩
  · intro _ _
    exact ⟨20,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T27.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T27.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T27

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_28, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T28
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T28.certificate
private def values (bits : Fin 3 → Bool) (i : Fin 64) : Bool :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 3 then ((true == bits 0) == bits 2) else (true == bits 2))) else (if i.val < 6 then (if i.val < 5 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 7 then ((true == bits 0) == bits 2) else (true == bits 2)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then (true == bits 0) else true) else (if i.val < 11 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 14 then (if i.val < 13 then (true == bits 0) else true) else (if i.val < 15 then ((true == bits 0) == bits 1) else (true == bits 1))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then (true == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 19 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2))) else (if i.val < 22 then (if i.val < 21 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 23 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 27 then true else true)) else (if i.val < 30 then (if i.val < 29 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 31 then (true == bits 0) else true))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 35 then (true == bits 2) else (true == bits 2))) else (if i.val < 38 then (if i.val < 37 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 39 then (true == bits 2) else ((true == bits 0) == bits 2)))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then true else (true == bits 0)) else (if i.val < 43 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 46 then (if i.val < 45 then true else (true == bits 0)) else (if i.val < 47 then (true == bits 1) else ((true == bits 0) == bits 1))))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then ((true == bits 0) == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 51 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2))) else (if i.val < 54 then (if i.val < 53 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 55 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2)))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 59 then (true == bits 0) else true)) else (if i.val < 62 then (if i.val < 61 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 63 then (true == bits 0) else true))))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward1 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 2 else 3) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 5) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 7) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 8 else 9)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 10 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 12 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 14 else 15))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 16 else 17) else (if i.val < 35 then 0 else 0)) else (if i.val < 38 then (if i.val < 37 then 18 else 19) else (if i.val < 39 then 0 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 20 else 21) else (if i.val < 43 then 0 else 0)) else (if i.val < 46 then (if i.val < 45 then 22 else 23) else (if i.val < 47 then 0 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 0) else (if i.val < 51 then 24 else 25)) else (if i.val < 54 then (if i.val < 53 then 0 else 0) else (if i.val < 55 then 26 else 27))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 0) else (if i.val < 59 then 28 else 29)) else (if i.val < 62 then (if i.val < 61 then 0 else 0) else (if i.val < 63 then 30 else 31))))))
private def backward1 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 4 else 5)) else (if j.val < 6 then (if j.val < 5 then 8 else 9) else (if j.val < 7 then 12 else 13))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 18 else 19) else (if j.val < 11 then 22 else 23)) else (if j.val < 14 then (if j.val < 13 then 26 else 27) else (if j.val < 15 then 30 else 31)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 32 else 33) else (if j.val < 19 then 36 else 37)) else (if j.val < 22 then (if j.val < 21 then 40 else 41) else (if j.val < 23 then 44 else 45))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 50 else 51) else (if j.val < 27 then 54 else 55)) else (if j.val < 30 then (if j.val < 29 then 58 else 59) else (if j.val < 31 then 62 else 63)))))
private theorem forward_checked1 : ∀ i,
    characters.values (binaryAssignment (1 : Fin 8)) i = true →
    registry.rows 17 (forward1 i) = permutationConjugateCode conjugator1 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked1 : ∀ j,
    characters.values (binaryAssignment (1 : Fin 8)) (backward1 j) = true ∧
    registry.rows 17 j = permutationConjugateCode conjugator1 (C.rows (backward1 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator5 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward5 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 2 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 5) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 7) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 9) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 10 else 11) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 12 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 14 else 15))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 0) else (if i.val < 35 then 16 else 17)) else (if i.val < 38 then (if i.val < 37 then 0 else 0) else (if i.val < 39 then 18 else 19))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 20 else 21) else (if i.val < 43 then 0 else 0)) else (if i.val < 46 then (if i.val < 45 then 22 else 23) else (if i.val < 47 then 0 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 24 else 25) else (if i.val < 51 then 0 else 0)) else (if i.val < 54 then (if i.val < 53 then 26 else 27) else (if i.val < 55 then 0 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 0) else (if i.val < 59 then 28 else 29)) else (if i.val < 62 then (if i.val < 61 then 0 else 0) else (if i.val < 63 then 30 else 31))))))
private def backward5 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 6 else 7)) else (if j.val < 6 then (if j.val < 5 then 8 else 9) else (if j.val < 7 then 12 else 13))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 17) else (if j.val < 11 then 20 else 21)) else (if j.val < 14 then (if j.val < 13 then 26 else 27) else (if j.val < 15 then 30 else 31)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 34 else 35) else (if j.val < 19 then 38 else 39)) else (if j.val < 22 then (if j.val < 21 then 40 else 41) else (if j.val < 23 then 44 else 45))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 48 else 49) else (if j.val < 27 then 52 else 53)) else (if j.val < 30 then (if j.val < 29 then 58 else 59) else (if j.val < 31 then 62 else 63)))))
private theorem forward_checked5 : ∀ i,
    characters.values (binaryAssignment (5 : Fin 8)) i = true →
    registry.rows 12 (forward5 i) = permutationConjugateCode conjugator5 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked5 : ∀ j,
    characters.values (binaryAssignment (5 : Fin 8)) (backward5 j) = true ∧
    registry.rows 12 j = permutationConjugateCode conjugator5 (C.rows (backward5 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 32 else 33) else (if i.val < 35 then 34 else 35)) else (if i.val < 38 then (if i.val < 37 then 36 else 37) else (if i.val < 39 then 38 else 39))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 40 else 41) else (if i.val < 43 then 42 else 43)) else (if i.val < 46 then (if i.val < 45 then 44 else 45) else (if i.val < 47 then 46 else 47)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 48 else 49) else (if i.val < 51 then 50 else 51)) else (if i.val < 54 then (if i.val < 53 then 52 else 53) else (if i.val < 55 then 54 else 55))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 56 else 57) else (if i.val < 59 then 58 else 59)) else (if i.val < 62 then (if i.val < 61 then 60 else 61) else (if i.val < 63 then 62 else 63))))))
private def backward7 (j : Fin 64) : Fin 64 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 32 else 33) else (if j.val < 35 then 34 else 35)) else (if j.val < 38 then (if j.val < 37 then 36 else 37) else (if j.val < 39 then 38 else 39))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 40 else 41) else (if j.val < 43 then 42 else 43)) else (if j.val < 46 then (if j.val < 45 then 44 else 45) else (if j.val < 47 then 46 else 47)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 48 else 49) else (if j.val < 51 then 50 else 51)) else (if j.val < 54 then (if j.val < 53 then 52 else 53) else (if j.val < 55 then 54 else 55))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 56 else 57) else (if j.val < 59 then 58 else 59)) else (if j.val < 62 then (if j.val < 61 then 60 else 61) else (if j.val < 63 then 62 else 63))))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 8)) i = true →
    registry.rows 21 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 8)) (backward7 j) = true ∧
    registry.rows 21 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem checked : ∀ bits : Fin 3 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 3 bits
  fin_cases b
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (0 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (0 : Fin 8)) i ==
        binaryAssignment (0 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨17,conjugator1,
      fun i hi => ⟨forward1 i,forward_checked1 i hi⟩,
      fun j => ⟨backward1 j,backward_checked1 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (2 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (2 : Fin 8)) i ==
        binaryAssignment (2 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (3 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (4 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (4 : Fin 8)) i ==
        binaryAssignment (4 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨12,conjugator5,
      fun i hi => ⟨forward5 i,forward_checked5 i hi⟩,
      fun j => ⟨backward5 j,backward_checked5 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (6 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (6 : Fin 8)) i ==
        binaryAssignment (6 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨21,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T28.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T28.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T28

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_29, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T29
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T29.certificate
private def values (bits : Fin 5 → Bool) (i : Fin 64) : Bool :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 0) else ((true == bits 0) == bits 4)) else (if i.val < 3 then (((true == bits 0) == bits 3) == bits 4) else ((true == bits 0) == bits 3))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 0) == bits 4) else (true == bits 0)) else (if i.val < 7 then ((true == bits 0) == bits 3) else (((true == bits 0) == bits 3) == bits 4)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then (((true == bits 1) == bits 3) == bits 4) else ((true == bits 1) == bits 3)) else (if i.val < 11 then (true == bits 1) else ((true == bits 1) == bits 4))) else (if i.val < 14 then (if i.val < 13 then ((true == bits 1) == bits 3) else (((true == bits 1) == bits 3) == bits 4)) else (if i.val < 15 then ((true == bits 1) == bits 4) else (true == bits 1))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then ((true == bits 0) == bits 1) else ((true == bits 0) == bits 4)) else (if i.val < 19 then (((true == bits 0) == bits 3) == bits 4) else ((true == bits 0) == bits 3))) else (if i.val < 22 then (if i.val < 21 then ((true == bits 0) == bits 4) else (true == bits 0)) else (if i.val < 23 then ((true == bits 0) == bits 3) else (((true == bits 0) == bits 3) == bits 4)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then ((true == bits 2) == bits 4) else (true == bits 2)) else (if i.val < 27 then ((true == bits 2) == bits 3) else (((true == bits 2) == bits 3) == bits 4))) else (if i.val < 30 then (if i.val < 29 then (true == bits 2) else ((true == bits 2) == bits 4)) else (if i.val < 31 then (((true == bits 2) == bits 3) == bits 4) else ((true == bits 2) == bits 3)))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then ((true == bits 2) == bits 3) else ((((true == bits 0) == bits 2) == bits 3) == bits 4)) else (if i.val < 35 then ((true == bits 2) == bits 4) else ((true == bits 0) == bits 2))) else (if i.val < 38 then (if i.val < 37 then (((true == bits 2) == bits 3) == bits 4) else ((true == bits 2) == bits 3)) else (if i.val < 39 then (true == bits 2) else (((true == bits 0) == bits 2) == bits 4)))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then ((true == bits 2) == bits 4) else ((true == bits 1) == bits 2)) else (if i.val < 43 then (((true == bits 1) == bits 2) == bits 3) else ((((true == bits 0) == bits 2) == bits 3) == bits 4))) else (if i.val < 46 then (if i.val < 45 then (true == bits 2) else (((true == bits 1) == bits 2) == bits 4)) else (if i.val < 47 then ((((true == bits 1) == bits 2) == bits 3) == bits 4) else ((true == bits 2) == bits 3))))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then ((true == bits 2) == bits 3) else ((((true == bits 1) == bits 2) == bits 3) == bits 4)) else (if i.val < 51 then (((true == bits 0) == bits 2) == bits 4) else ((true == bits 0) == bits 2))) else (if i.val < 54 then (if i.val < 53 then (((true == bits 2) == bits 3) == bits 4) else (((true == bits 1) == bits 2) == bits 3)) else (if i.val < 55 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 2) == bits 4)))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then ((true == bits 3) == bits 4) else (true == bits 3)) else (if i.val < 59 then true else (true == bits 4))) else (if i.val < 62 then (if i.val < 61 then (true == bits 3) else ((true == bits 3) == bits 4)) else (if i.val < 63 then (true == bits 4) else true))))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,7,3,6,4,5,2] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,7,3,5,6,4,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward3 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 5 else 0) else (if i.val < 3 then 6 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 4) else (if i.val < 7 then 0 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 1 else 0) else (if i.val < 11 then 2 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 0) else (if i.val < 15 then 0 else 3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 9 else 0) else (if i.val < 19 then 10 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 8) else (if i.val < 23 then 0 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 27 else 0) else (if i.val < 27 then 26 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 24) else (if i.val < 31 then 0 else 25))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 15 else 0) else (if i.val < 35 then 14 else 0)) else (if i.val < 38 then (if i.val < 37 then 0 else 12) else (if i.val < 39 then 0 else 13))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 23 else 0) else (if i.val < 43 then 22 else 0)) else (if i.val < 46 then (if i.val < 45 then 0 else 20) else (if i.val < 47 then 0 else 21)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 19 else 0) else (if i.val < 51 then 18 else 0)) else (if i.val < 54 then (if i.val < 53 then 0 else 16) else (if i.val < 55 then 0 else 17))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 29 else 0) else (if i.val < 59 then 30 else 0)) else (if i.val < 62 then (if i.val < 61 then 0 else 28) else (if i.val < 63 then 0 else 31))))))
private def backward3 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 13 else 8) else (if j.val < 3 then 10 else 15)) else (if j.val < 6 then (if j.val < 5 then 5 else 0) else (if j.val < 7 then 2 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 21 else 16) else (if j.val < 11 then 18 else 23)) else (if j.val < 14 then (if j.val < 13 then 37 else 39) else (if j.val < 15 then 34 else 32)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 53 else 55) else (if j.val < 19 then 50 else 48)) else (if j.val < 22 then (if j.val < 21 then 45 else 47) else (if j.val < 23 then 42 else 40))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 29 else 31) else (if j.val < 27 then 26 else 24)) else (if j.val < 30 then (if j.val < 29 then 61 else 56) else (if j.val < 31 then 58 else 63)))))
private theorem forward_checked3 : ∀ i,
    characters.values (binaryAssignment (3 : Fin 32)) i = true →
    registry.rows 14 (forward3 i) = permutationConjugateCode conjugator3 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked3 : ∀ j,
    characters.values (binaryAssignment (3 : Fin 32)) (backward3 j) = true ∧
    registry.rows 14 j = permutationConjugateCode conjugator3 (C.rows (backward3 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 2) else (if i.val < 7 then 0 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 0 else 7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 0) else (if i.val < 19 then 9 else 0)) else (if i.val < 22 then (if i.val < 21 then 0 else 10) else (if i.val < 23 then 0 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 12) else (if i.val < 27 then 0 else 13)) else (if i.val < 30 then (if i.val < 29 then 14 else 0) else (if i.val < 31 then 15 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 16) else (if i.val < 35 then 0 else 17)) else (if i.val < 38 then (if i.val < 37 then 18 else 0) else (if i.val < 39 then 19 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 20) else (if i.val < 43 then 0 else 21)) else (if i.val < 46 then (if i.val < 45 then 22 else 0) else (if i.val < 47 then 23 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 24) else (if i.val < 51 then 0 else 25)) else (if i.val < 54 then (if i.val < 53 then 26 else 0) else (if i.val < 55 then 27 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 28 else 0) else (if i.val < 59 then 29 else 0)) else (if i.val < 62 then (if i.val < 61 then 0 else 30) else (if i.val < 63 then 0 else 31))))))
private def backward7 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 2) else (if j.val < 3 then 5 else 7)) else (if j.val < 6 then (if j.val < 5 then 8 else 10) else (if j.val < 7 then 13 else 15))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 18) else (if j.val < 11 then 21 else 23)) else (if j.val < 14 then (if j.val < 13 then 25 else 27) else (if j.val < 15 then 28 else 30)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 33 else 35) else (if j.val < 19 then 36 else 38)) else (if j.val < 22 then (if j.val < 21 then 41 else 43) else (if j.val < 23 then 44 else 46))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 49 else 51) else (if j.val < 27 then 52 else 54)) else (if j.val < 30 then (if j.val < 29 then 56 else 58) else (if j.val < 31 then 61 else 63)))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 32)) i = true →
    registry.rows 14 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 32)) (backward7 j) = true ∧
    registry.rows 14 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator11 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,6,5,4,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,6,5,4,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward11 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 6) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 4 else 0) else (if i.val < 15 then 0 else 7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 10 else 0) else (if i.val < 19 then 0 else 9)) else (if i.val < 22 then (if i.val < 21 then 0 else 8) else (if i.val < 23 then 11 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 14 else 0) else (if i.val < 27 then 0 else 15)) else (if i.val < 30 then (if i.val < 29 then 0 else 12) else (if i.val < 31 then 13 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 26) else (if i.val < 35 then 27 else 0)) else (if i.val < 38 then (if i.val < 37 then 24 else 0) else (if i.val < 39 then 0 else 25))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 22 else 0) else (if i.val < 43 then 0 else 23)) else (if i.val < 46 then (if i.val < 45 then 0 else 20) else (if i.val < 47 then 21 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 18) else (if i.val < 51 then 19 else 0)) else (if i.val < 54 then (if i.val < 53 then 16 else 0) else (if i.val < 55 then 0 else 17))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 30) else (if i.val < 59 then 29 else 0)) else (if i.val < 62 then (if i.val < 61 then 28 else 0) else (if i.val < 63 then 0 else 31))))))
private def backward11 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 5 else 3) else (if j.val < 3 then 0 else 6)) else (if j.val < 6 then (if j.val < 5 then 12 else 10) else (if j.val < 7 then 9 else 15))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 21 else 19) else (if j.val < 11 then 16 else 22)) else (if j.val < 14 then (if j.val < 13 then 29 else 30) else (if j.val < 15 then 24 else 27)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 52 else 55) else (if j.val < 19 then 49 else 50)) else (if j.val < 22 then (if j.val < 21 then 45 else 46) else (if j.val < 23 then 40 else 43))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 36 else 39) else (if j.val < 27 then 33 else 34)) else (if j.val < 30 then (if j.val < 29 then 60 else 58) else (if j.val < 31 then 57 else 63)))))
private theorem forward_checked11 : ∀ i,
    characters.values (binaryAssignment (11 : Fin 32)) i = true →
    registry.rows 15 (forward11 i) = permutationConjugateCode conjugator11 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked11 : ∀ j,
    characters.values (binaryAssignment (11 : Fin 32)) (backward11 j) = true ∧
    registry.rows 15 j = permutationConjugateCode conjugator11 (C.rows (backward11 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator15 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward15 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 2) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 4) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 0) else (if i.val < 15 then 0 else 7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 0) else (if i.val < 19 then 0 else 9)) else (if i.val < 22 then (if i.val < 21 then 0 else 10) else (if i.val < 23 then 11 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 12) else (if i.val < 27 then 13 else 0)) else (if i.val < 30 then (if i.val < 29 then 14 else 0) else (if i.val < 31 then 0 else 15))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 16 else 0) else (if i.val < 35 then 0 else 17)) else (if i.val < 38 then (if i.val < 37 then 0 else 18) else (if i.val < 39 then 19 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 20) else (if i.val < 43 then 21 else 0)) else (if i.val < 46 then (if i.val < 45 then 22 else 0) else (if i.val < 47 then 0 else 23)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 24 else 0) else (if i.val < 51 then 0 else 25)) else (if i.val < 54 then (if i.val < 53 then 0 else 26) else (if i.val < 55 then 27 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 28) else (if i.val < 59 then 29 else 0)) else (if i.val < 62 then (if i.val < 61 then 30 else 0) else (if i.val < 63 then 0 else 31))))))
private def backward15 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 3) else (if j.val < 3 then 5 else 6)) else (if j.val < 6 then (if j.val < 5 then 9 else 10) else (if j.val < 7 then 12 else 15))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 19) else (if j.val < 11 then 21 else 22)) else (if j.val < 14 then (if j.val < 13 then 25 else 26) else (if j.val < 15 then 28 else 31)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 32 else 35) else (if j.val < 19 then 37 else 38)) else (if j.val < 22 then (if j.val < 21 then 41 else 42) else (if j.val < 23 then 44 else 47))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 48 else 51) else (if j.val < 27 then 53 else 54)) else (if j.val < 30 then (if j.val < 29 then 57 else 58) else (if j.val < 31 then 60 else 63)))))
private theorem forward_checked15 : ∀ i,
    characters.values (binaryAssignment (15 : Fin 32)) i = true →
    registry.rows 15 (forward15 i) = permutationConjugateCode conjugator15 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked15 : ∀ j,
    characters.values (binaryAssignment (15 : Fin 32)) (backward15 j) = true ∧
    registry.rows 15 j = permutationConjugateCode conjugator15 (C.rows (backward15 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator19 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,2,4,1,3,5,7,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,3,1,4,2,5,7,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward19 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 4 else 5) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 20 else 21) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 12 else 13)) else (if i.val < 14 then (if i.val < 13 then 0 else 0) else (if i.val < 15 then 28 else 29)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 6 else 7) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 22 else 23) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 8 else 9)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 24 else 25))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 1) else (if i.val < 35 then 0 else 0)) else (if i.val < 38 then (if i.val < 37 then 16 else 17) else (if i.val < 39 then 0 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 0) else (if i.val < 43 then 10 else 11)) else (if i.val < 46 then (if i.val < 45 then 0 else 0) else (if i.val < 47 then 26 else 27)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 2 else 3) else (if i.val < 51 then 0 else 0)) else (if i.val < 54 then (if i.val < 53 then 18 else 19) else (if i.val < 55 then 0 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 0) else (if i.val < 59 then 14 else 15)) else (if i.val < 62 then (if i.val < 61 then 0 else 0) else (if i.val < 63 then 30 else 31))))))
private def backward19 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 32 else 33) else (if j.val < 3 then 48 else 49)) else (if j.val < 6 then (if j.val < 5 then 0 else 1) else (if j.val < 7 then 16 else 17))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 26 else 27) else (if j.val < 11 then 42 else 43)) else (if j.val < 14 then (if j.val < 13 then 10 else 11) else (if j.val < 15 then 58 else 59)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 36 else 37) else (if j.val < 19 then 52 else 53)) else (if j.val < 22 then (if j.val < 21 then 4 else 5) else (if j.val < 23 then 20 else 21))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 30 else 31) else (if j.val < 27 then 46 else 47)) else (if j.val < 30 then (if j.val < 29 then 14 else 15) else (if j.val < 31 then 62 else 63)))))
private theorem forward_checked19 : ∀ i,
    characters.values (binaryAssignment (19 : Fin 32)) i = true →
    registry.rows 16 (forward19 i) = permutationConjugateCode conjugator19 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked19 : ∀ j,
    characters.values (binaryAssignment (19 : Fin 32)) (backward19 j) = true ∧
    registry.rows 16 j = permutationConjugateCode conjugator19 (C.rows (backward19 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator23 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,7,3,5,4,6,2] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,7,3,5,4,6,2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward23 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 4 else 9) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 10 else 7) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 0 else 29)) else (if i.val < 14 then (if i.val < 13 then 0 else 0) else (if i.val < 15 then 30 else 3)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 5) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 6 else 11) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 20 else 25) else (if i.val < 27 then 0 else 0)) else (if i.val < 30 then (if i.val < 29 then 26 else 23) else (if i.val < 31 then 0 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 0) else (if i.val < 35 then 12 else 17)) else (if i.val < 38 then (if i.val < 37 then 0 else 0) else (if i.val < 39 then 18 else 15))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 24 else 21) else (if i.val < 43 then 0 else 0)) else (if i.val < 46 then (if i.val < 45 then 22 else 27) else (if i.val < 47 then 0 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 0) else (if i.val < 51 then 16 else 13)) else (if i.val < 54 then (if i.val < 53 then 0 else 0) else (if i.val < 55 then 14 else 19))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 0) else (if i.val < 59 then 28 else 1)) else (if i.val < 62 then (if i.val < 61 then 0 else 0) else (if i.val < 63 then 2 else 31))))))
private def backward23 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 10 else 59) else (if j.val < 3 then 62 else 15)) else (if j.val < 6 then (if j.val < 5 then 0 else 17) else (if j.val < 7 then 20 else 5))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 1) else (if j.val < 11 then 4 else 21)) else (if j.val < 14 then (if j.val < 13 then 34 else 51) else (if j.val < 15 then 54 else 39)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 50 else 35) else (if j.val < 19 then 38 else 55)) else (if j.val < 22 then (if j.val < 21 then 24 else 41) else (if j.val < 23 then 44 else 29))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 40 else 25) else (if j.val < 27 then 28 else 45)) else (if j.val < 30 then (if j.val < 29 then 58 else 11) else (if j.val < 31 then 14 else 63)))))
private theorem forward_checked23 : ∀ i,
    characters.values (binaryAssignment (23 : Fin 32)) i = true →
    registry.rows 18 (forward23 i) = permutationConjugateCode conjugator23 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked23 : ∀ j,
    characters.values (binaryAssignment (23 : Fin 32)) (backward23 j) = true ∧
    registry.rows 18 j = permutationConjugateCode conjugator23 (C.rows (backward23 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator31 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward31 (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 32 else 33) else (if i.val < 35 then 34 else 35)) else (if i.val < 38 then (if i.val < 37 then 36 else 37) else (if i.val < 39 then 38 else 39))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 40 else 41) else (if i.val < 43 then 42 else 43)) else (if i.val < 46 then (if i.val < 45 then 44 else 45) else (if i.val < 47 then 46 else 47)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 48 else 49) else (if i.val < 51 then 50 else 51)) else (if i.val < 54 then (if i.val < 53 then 52 else 53) else (if i.val < 55 then 54 else 55))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 56 else 57) else (if i.val < 59 then 58 else 59)) else (if i.val < 62 then (if i.val < 61 then 60 else 61) else (if i.val < 63 then 62 else 63))))))
private def backward31 (j : Fin 64) : Fin 64 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 32 else 33) else (if j.val < 35 then 34 else 35)) else (if j.val < 38 then (if j.val < 37 then 36 else 37) else (if j.val < 39 then 38 else 39))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 40 else 41) else (if j.val < 43 then 42 else 43)) else (if j.val < 46 then (if j.val < 45 then 44 else 45) else (if j.val < 47 then 46 else 47)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 48 else 49) else (if j.val < 51 then 50 else 51)) else (if j.val < 54 then (if j.val < 53 then 52 else 53) else (if j.val < 55 then 54 else 55))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 56 else 57) else (if j.val < 59 then 58 else 59)) else (if j.val < 62 then (if j.val < 61 then 60 else 61) else (if j.val < 63 then 62 else 63))))))
private theorem forward_checked31 : ∀ i,
    characters.values (binaryAssignment (31 : Fin 32)) i = true →
    registry.rows 22 (forward31 i) = permutationConjugateCode conjugator31 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked31 : ∀ j,
    characters.values (binaryAssignment (31 : Fin 32)) (backward31 j) = true ∧
    registry.rows 22 j = permutationConjugateCode conjugator31 (C.rows (backward31 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem checked : ∀ bits : Fin 5 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 5 bits
  fin_cases b
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (0 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (0 : Fin 32)) i ==
        binaryAssignment (0 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (1 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (1 : Fin 32)) i ==
        binaryAssignment (1 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (2 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (2 : Fin 32)) i ==
        binaryAssignment (2 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨14,conjugator3,
      fun i hi => ⟨forward3 i,forward_checked3 i hi⟩,
      fun j => ⟨backward3 j,backward_checked3 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (4 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (4 : Fin 32)) i ==
        binaryAssignment (4 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (5 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (5 : Fin 32)) i ==
        binaryAssignment (5 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (6 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (6 : Fin 32)) i ==
        binaryAssignment (6 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨14,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (8 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (8 : Fin 32)) i ==
        binaryAssignment (8 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (9 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (9 : Fin 32)) i ==
        binaryAssignment (9 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (10 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (10 : Fin 32)) i ==
        binaryAssignment (10 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨15,conjugator11,
      fun i hi => ⟨forward11 i,forward_checked11 i hi⟩,
      fun j => ⟨backward11 j,backward_checked11 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (12 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (12 : Fin 32)) i ==
        binaryAssignment (12 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (13 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (13 : Fin 32)) i ==
        binaryAssignment (13 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (14 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (14 : Fin 32)) i ==
        binaryAssignment (14 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨15,conjugator15,
      fun i hi => ⟨forward15 i,forward_checked15 i hi⟩,
      fun j => ⟨backward15 j,backward_checked15 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (16 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (16 : Fin 32)) i ==
        binaryAssignment (16 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (17 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (17 : Fin 32)) i ==
        binaryAssignment (17 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (18 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (18 : Fin 32)) i ==
        binaryAssignment (18 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨16,conjugator19,
      fun i hi => ⟨forward19 i,forward_checked19 i hi⟩,
      fun j => ⟨backward19 j,backward_checked19 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (20 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (20 : Fin 32)) i ==
        binaryAssignment (20 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (21 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (21 : Fin 32)) i ==
        binaryAssignment (21 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (22 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (22 : Fin 32)) i ==
        binaryAssignment (22 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨18,conjugator23,
      fun i hi => ⟨forward23 i,forward_checked23 i hi⟩,
      fun j => ⟨backward23 j,backward_checked23 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (24 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (24 : Fin 32)) i ==
        binaryAssignment (24 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (25 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (25 : Fin 32)) i ==
        binaryAssignment (25 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (26 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (26 : Fin 32)) i ==
        binaryAssignment (26 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (27 : Fin 32)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (28 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (28 : Fin 32)) i ==
        binaryAssignment (28 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (29 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (29 : Fin 32)) i ==
        binaryAssignment (29 : Fin 32) j)) from by decide +kernel) hs)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (30 : Fin 32))
      (C.next i j) = (characters.values (binaryAssignment (30 : Fin 32)) i ==
        binaryAssignment (30 : Fin 32) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨22,conjugator31,
      fun i hi => ⟨forward31 i,forward_checked31 i hi⟩,
      fun j => ⟨backward31 j,backward_checked31 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T29.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T29.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T29

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_30, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T30
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T30.certificate
private def values (bits : Fin 3 → Bool) (i : Fin 64) : Bool :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 3 then ((true == bits 0) == bits 2) else (true == bits 2))) else (if i.val < 6 then (if i.val < 5 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 7 then ((true == bits 0) == bits 2) else (true == bits 2)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then true else (true == bits 0)) else (if i.val < 11 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 14 then (if i.val < 13 then true else (true == bits 0)) else (if i.val < 15 then ((true == bits 0) == bits 1) else (true == bits 1))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then ((true == bits 0) == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 19 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2))) else (if i.val < 22 then (if i.val < 21 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 23 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 27 then (true == bits 0) else true)) else (if i.val < 30 then (if i.val < 29 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 31 then (true == bits 0) else true))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 35 then (true == bits 2) else ((true == bits 0) == bits 2))) else (if i.val < 38 then (if i.val < 37 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 39 then (true == bits 2) else (true == bits 2)))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then (true == bits 0) else true) else (if i.val < 43 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 46 then (if i.val < 45 then (true == bits 0) else true) else (if i.val < 47 then (true == bits 1) else ((true == bits 0) == bits 1))))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then ((true == bits 0) == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 51 then ((true == bits 1) == bits 2) else ((true == bits 1) == bits 2))) else (if i.val < 54 then (if i.val < 53 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 55 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2)))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 59 then (true == bits 0) else true)) else (if i.val < 62 then (if i.val < 61 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 63 then (true == bits 0) else true))))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward1 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 2 else 3) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 5) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 7) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 8 else 9)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 10 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 12 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 14 else 15))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 16 else 17) else (if i.val < 35 then 0 else 0)) else (if i.val < 38 then (if i.val < 37 then 18 else 19) else (if i.val < 39 then 0 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 20 else 21) else (if i.val < 43 then 0 else 0)) else (if i.val < 46 then (if i.val < 45 then 22 else 23) else (if i.val < 47 then 0 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 0) else (if i.val < 51 then 24 else 25)) else (if i.val < 54 then (if i.val < 53 then 0 else 0) else (if i.val < 55 then 26 else 27))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 0) else (if i.val < 59 then 28 else 29)) else (if i.val < 62 then (if i.val < 61 then 0 else 0) else (if i.val < 63 then 30 else 31))))))
private def backward1 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 4 else 5)) else (if j.val < 6 then (if j.val < 5 then 8 else 9) else (if j.val < 7 then 12 else 13))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 18 else 19) else (if j.val < 11 then 22 else 23)) else (if j.val < 14 then (if j.val < 13 then 26 else 27) else (if j.val < 15 then 30 else 31)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 32 else 33) else (if j.val < 19 then 36 else 37)) else (if j.val < 22 then (if j.val < 21 then 40 else 41) else (if j.val < 23 then 44 else 45))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 50 else 51) else (if j.val < 27 then 54 else 55)) else (if j.val < 30 then (if j.val < 29 then 58 else 59) else (if j.val < 31 then 62 else 63)))))
private theorem forward_checked1 : ∀ i,
    characters.values (binaryAssignment (1 : Fin 8)) i = true →
    registry.rows 17 (forward1 i) = permutationConjugateCode conjugator1 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked1 : ∀ j,
    characters.values (binaryAssignment (1 : Fin 8)) (backward1 j) = true ∧
    registry.rows 17 j = permutationConjugateCode conjugator1 (C.rows (backward1 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator5 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward5 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 2 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 5) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 7) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 9) else (if i.val < 19 then 0 else 0)) else (if i.val < 22 then (if i.val < 21 then 10 else 11) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 12 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 14 else 15))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 0) else (if i.val < 35 then 16 else 17)) else (if i.val < 38 then (if i.val < 37 then 0 else 0) else (if i.val < 39 then 18 else 19))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 20 else 21) else (if i.val < 43 then 0 else 0)) else (if i.val < 46 then (if i.val < 45 then 22 else 23) else (if i.val < 47 then 0 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 24 else 25) else (if i.val < 51 then 0 else 0)) else (if i.val < 54 then (if i.val < 53 then 26 else 27) else (if i.val < 55 then 0 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 0) else (if i.val < 59 then 28 else 29)) else (if i.val < 62 then (if i.val < 61 then 0 else 0) else (if i.val < 63 then 30 else 31))))))
private def backward5 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 6 else 7)) else (if j.val < 6 then (if j.val < 5 then 8 else 9) else (if j.val < 7 then 12 else 13))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 17) else (if j.val < 11 then 20 else 21)) else (if j.val < 14 then (if j.val < 13 then 26 else 27) else (if j.val < 15 then 30 else 31)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 34 else 35) else (if j.val < 19 then 38 else 39)) else (if j.val < 22 then (if j.val < 21 then 40 else 41) else (if j.val < 23 then 44 else 45))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 48 else 49) else (if j.val < 27 then 52 else 53)) else (if j.val < 30 then (if j.val < 29 then 58 else 59) else (if j.val < 31 then 62 else 63)))))
private theorem forward_checked5 : ∀ i,
    characters.values (binaryAssignment (5 : Fin 8)) i = true →
    registry.rows 16 (forward5 i) = permutationConjugateCode conjugator5 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked5 : ∀ j,
    characters.values (binaryAssignment (5 : Fin 8)) (backward5 j) = true ∧
    registry.rows 16 j = permutationConjugateCode conjugator5 (C.rows (backward5 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 32 else 33) else (if i.val < 35 then 34 else 35)) else (if i.val < 38 then (if i.val < 37 then 36 else 37) else (if i.val < 39 then 38 else 39))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 40 else 41) else (if i.val < 43 then 42 else 43)) else (if i.val < 46 then (if i.val < 45 then 44 else 45) else (if i.val < 47 then 46 else 47)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 48 else 49) else (if i.val < 51 then 50 else 51)) else (if i.val < 54 then (if i.val < 53 then 52 else 53) else (if i.val < 55 then 54 else 55))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 56 else 57) else (if i.val < 59 then 58 else 59)) else (if i.val < 62 then (if i.val < 61 then 60 else 61) else (if i.val < 63 then 62 else 63))))))
private def backward7 (j : Fin 64) : Fin 64 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 32 else 33) else (if j.val < 35 then 34 else 35)) else (if j.val < 38 then (if j.val < 37 then 36 else 37) else (if j.val < 39 then 38 else 39))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 40 else 41) else (if j.val < 43 then 42 else 43)) else (if j.val < 46 then (if j.val < 45 then 44 else 45) else (if j.val < 47 then 46 else 47)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 48 else 49) else (if j.val < 51 then 50 else 51)) else (if j.val < 54 then (if j.val < 53 then 52 else 53) else (if j.val < 55 then 54 else 55))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 56 else 57) else (if j.val < 59 then 58 else 59)) else (if j.val < 62 then (if j.val < 61 then 60 else 61) else (if j.val < 63 then 62 else 63))))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 8)) i = true →
    registry.rows 23 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 8)) (backward7 j) = true ∧
    registry.rows 23 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem checked : ∀ bits : Fin 3 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 3 bits
  fin_cases b
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (0 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (0 : Fin 8)) i ==
        binaryAssignment (0 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨17,conjugator1,
      fun i hi => ⟨forward1 i,forward_checked1 i hi⟩,
      fun j => ⟨backward1 j,backward_checked1 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (2 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (2 : Fin 8)) i ==
        binaryAssignment (2 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (3 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (4 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (4 : Fin 8)) i ==
        binaryAssignment (4 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨16,conjugator5,
      fun i hi => ⟨forward5 i,forward_checked5 i hi⟩,
      fun j => ⟨backward5 j,backward_checked5 j⟩⟩
  · intro hs _
    exact False.elim ((show ¬(∀ i j, characters.values (binaryAssignment (6 : Fin 8))
      (C.next i j) = (characters.values (binaryAssignment (6 : Fin 8)) i ==
        binaryAssignment (6 : Fin 8) j)) from by decide +kernel) hs)
  · intro _ _
    exact ⟨23,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T30.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T30.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T30

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_31, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T31
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T31.certificate
private def values (bits : Fin 3 → Bool) (i : Fin 64) : Bool :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 3 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 6 then (if i.val < 5 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 7 then (true == bits 1) else ((true == bits 0) == bits 1)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then (true == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 11 then ((true == bits 0) == bits 2) else (true == bits 2))) else (if i.val < 14 then (if i.val < 13 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 15 then (true == bits 2) else ((true == bits 0) == bits 2))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2)) else (if i.val < 19 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2))) else (if i.val < 22 then (if i.val < 21 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 23 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then true else (true == bits 0)) else (if i.val < 27 then (true == bits 0) else true)) else (if i.val < 30 then (if i.val < 29 then (true == bits 0) else true) else (if i.val < 31 then true else (true == bits 0)))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 35 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 38 then (if i.val < 37 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 39 then ((true == bits 0) == bits 1) else (true == bits 1)))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 43 then (true == bits 2) else ((true == bits 0) == bits 2))) else (if i.val < 46 then (if i.val < 45 then (true == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 47 then ((true == bits 0) == bits 2) else (true == bits 2))))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 51 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2))) else (if i.val < 54 then (if i.val < 53 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2)) else (if i.val < 55 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then (true == bits 0) else true) else (if i.val < 59 then true else (true == bits 0))) else (if i.val < 62 then (if i.val < 61 then true else (true == bits 0)) else (if i.val < 63 then (true == bits 0) else true))))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,6,3,5,4,2,7,1] : Array (Fin 8))[x.val]!
  invFun x := (#[0,7,5,2,4,3,1,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 27) else (if i.val < 3 then 25 else 0)) else (if i.val < 6 then (if i.val < 5 then 11 else 0) else (if i.val < 7 then 0 else 9))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 2 else 0)) else (if i.val < 14 then (if i.val < 13 then 16 else 0) else (if i.val < 15 then 0 else 18)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 23 else 0) else (if i.val < 19 then 0 else 21)) else (if i.val < 22 then (if i.val < 21 then 0 else 7) else (if i.val < 23 then 5 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12 else 0) else (if i.val < 27 then 0 else 14)) else (if i.val < 30 then (if i.val < 29 then 0 else 28) else (if i.val < 31 then 30 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 26 else 0) else (if i.val < 35 then 0 else 24)) else (if i.val < 38 then (if i.val < 37 then 0 else 10) else (if i.val < 39 then 8 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 1 else 0) else (if i.val < 43 then 0 else 3)) else (if i.val < 46 then (if i.val < 45 then 0 else 17) else (if i.val < 47 then 19 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 22) else (if i.val < 51 then 20 else 0)) else (if i.val < 54 then (if i.val < 53 then 6 else 0) else (if i.val < 55 then 0 else 4))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 13) else (if i.val < 59 then 15 else 0)) else (if i.val < 62 then (if i.val < 61 then 29 else 0) else (if i.val < 63 then 0 else 31))))))
private def backward0 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 9 else 40) else (if j.val < 3 then 10 else 43)) else (if j.val < 6 then (if j.val < 5 then 55 else 22) else (if j.val < 7 then 52 else 21))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 38 else 7) else (if j.val < 11 then 37 else 4)) else (if j.val < 14 then (if j.val < 13 then 24 else 57) else (if j.val < 15 then 27 else 58)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 12 else 45) else (if j.val < 19 then 15 else 46)) else (if j.val < 22 then (if j.val < 21 then 50 else 19) else (if j.val < 23 then 49 else 16))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 35 else 2) else (if j.val < 27 then 32 else 1)) else (if j.val < 30 then (if j.val < 29 then 29 else 60) else (if j.val < 31 then 30 else 63)))))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 8)) i = true →
    registry.rows 17 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 8)) (backward0 j) = true ∧
    registry.rows 17 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,5,3,2,4,1,7,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,5,3,2,4,1,7,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward2 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 21 else 0) else (if i.val < 3 then 0 else 20)) else (if i.val < 6 then (if i.val < 5 then 0 else 5) else (if i.val < 7 then 4 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 3) else (if i.val < 11 then 2 else 0)) else (if i.val < 14 then (if i.val < 13 then 19 else 0) else (if i.val < 15 then 0 else 18)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 9) else (if i.val < 19 then 8 else 0)) else (if i.val < 22 then (if i.val < 21 then 25 else 0) else (if i.val < 23 then 0 else 24))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12 else 0) else (if i.val < 27 then 0 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 28) else (if i.val < 31 then 29 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 23) else (if i.val < 35 then 22 else 0)) else (if i.val < 38 then (if i.val < 37 then 7 else 0) else (if i.val < 39 then 0 else 6))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 1 else 0) else (if i.val < 43 then 0 else 0)) else (if i.val < 46 then (if i.val < 45 then 0 else 17) else (if i.val < 47 then 16 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 11 else 0) else (if i.val < 51 then 0 else 10)) else (if i.val < 54 then (if i.val < 53 then 0 else 27) else (if i.val < 55 then 26 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 14) else (if i.val < 59 then 15 else 0)) else (if i.val < 62 then (if i.val < 61 then 30 else 0) else (if i.val < 63 then 0 else 31))))))
private def backward2 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 43 else 40) else (if j.val < 3 then 10 else 9)) else (if j.val < 6 then (if j.val < 5 then 6 else 5) else (if j.val < 7 then 39 else 36))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 18 else 17) else (if j.val < 11 then 51 else 48)) else (if j.val < 14 then (if j.val < 13 then 24 else 27) else (if j.val < 15 then 57 else 58)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 46 else 45) else (if j.val < 19 then 15 else 12)) else (if j.val < 22 then (if j.val < 21 then 3 else 0) else (if j.val < 23 then 34 else 33))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 23 else 20) else (if j.val < 27 then 54 else 53)) else (if j.val < 30 then (if j.val < 29 then 29 else 30) else (if j.val < 31 then 60 else 63)))))
private theorem forward_checked2 : ∀ i,
    characters.values (binaryAssignment (2 : Fin 8)) i = true →
    registry.rows 17 (forward2 i) = permutationConjugateCode conjugator2 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked2 : ∀ j,
    characters.values (binaryAssignment (2 : Fin 8)) (backward2 j) = true ∧
    registry.rows 17 j = permutationConjugateCode conjugator2 (C.rows (backward2 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward4 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 0 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 0 else 5)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 8) else (if i.val < 19 then 9 else 0)) else (if i.val < 22 then (if i.val < 21 then 10 else 0) else (if i.val < 23 then 0 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12 else 0) else (if i.val < 27 then 0 else 13)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 15 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 16 else 0) else (if i.val < 35 then 0 else 17)) else (if i.val < 38 then (if i.val < 37 then 0 else 18) else (if i.val < 39 then 19 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 20) else (if i.val < 43 then 21 else 0)) else (if i.val < 46 then (if i.val < 45 then 22 else 0) else (if i.val < 47 then 0 else 23)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 24 else 0) else (if i.val < 51 then 0 else 25)) else (if i.val < 54 then (if i.val < 53 then 0 else 26) else (if i.val < 55 then 27 else 0))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 28) else (if i.val < 59 then 29 else 0)) else (if i.val < 62 then (if i.val < 61 then 30 else 0) else (if i.val < 63 then 0 else 31))))))
private def backward4 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 1 else 2) else (if j.val < 3 then 4 else 7)) else (if j.val < 6 then (if j.val < 5 then 8 else 11) else (if j.val < 7 then 13 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 17 else 18) else (if j.val < 11 then 20 else 23)) else (if j.val < 14 then (if j.val < 13 then 24 else 27) else (if j.val < 15 then 29 else 30)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 32 else 35) else (if j.val < 19 then 37 else 38)) else (if j.val < 22 then (if j.val < 21 then 41 else 42) else (if j.val < 23 then 44 else 47))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 48 else 51) else (if j.val < 27 then 53 else 54)) else (if j.val < 30 then (if j.val < 29 then 57 else 58) else (if j.val < 31 then 60 else 63)))))
private theorem forward_checked4 : ∀ i,
    characters.values (binaryAssignment (4 : Fin 8)) i = true →
    registry.rows 17 (forward4 i) = permutationConjugateCode conjugator4 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked4 : ∀ j,
    characters.values (binaryAssignment (4 : Fin 8)) (backward4 j) = true ∧
    registry.rows 17 j = permutationConjugateCode conjugator4 (C.rows (backward4 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator6 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,3,5,7,2,4,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,5,2,6,3,7,4] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward6 (i : Fin 64) : Fin 32 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 20 else 0) else (if i.val < 3 then 0 else 24)) else (if i.val < 6 then (if i.val < 5 then 0 else 25) else (if i.val < 7 then 21 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 12 else 0) else (if i.val < 11 then 0 else 16)) else (if i.val < 14 then (if i.val < 13 then 0 else 17) else (if i.val < 15 then 13 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 4 else 0) else (if i.val < 19 then 0 else 8)) else (if i.val < 22 then (if i.val < 21 then 0 else 9) else (if i.val < 23 then 5 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 0) else (if i.val < 27 then 0 else 28)) else (if i.val < 30 then (if i.val < 29 then 0 else 29) else (if i.val < 31 then 1 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 26) else (if i.val < 35 then 22 else 0)) else (if i.val < 38 then (if i.val < 37 then 23 else 0) else (if i.val < 39 then 0 else 27))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 18) else (if i.val < 43 then 14 else 0)) else (if i.val < 46 then (if i.val < 45 then 15 else 0) else (if i.val < 47 then 0 else 19)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 10) else (if i.val < 51 then 6 else 0)) else (if i.val < 54 then (if i.val < 53 then 7 else 0) else (if i.val < 55 then 0 else 11))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 30) else (if i.val < 59 then 2 else 0)) else (if i.val < 62 then (if i.val < 61 then 3 else 0) else (if i.val < 63 then 0 else 31))))))
private def backward6 (j : Fin 32) : Fin 64 :=
  (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 24 else 30) else (if j.val < 3 then 58 else 60)) else (if j.val < 6 then (if j.val < 5 then 16 else 22) else (if j.val < 7 then 50 else 52))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 19 else 21) else (if j.val < 11 then 49 else 55)) else (if j.val < 14 then (if j.val < 13 then 8 else 14) else (if j.val < 15 then 42 else 44)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 11 else 13) else (if j.val < 19 then 41 else 47)) else (if j.val < 22 then (if j.val < 21 then 0 else 6) else (if j.val < 23 then 34 else 36))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 3 else 5) else (if j.val < 27 then 33 else 39)) else (if j.val < 30 then (if j.val < 29 then 27 else 29) else (if j.val < 31 then 57 else 63)))))
private theorem forward_checked6 : ∀ i,
    characters.values (binaryAssignment (6 : Fin 8)) i = true →
    registry.rows 18 (forward6 i) = permutationConjugateCode conjugator6 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked6 : ∀ j,
    characters.values (binaryAssignment (6 : Fin 8)) (backward6 j) = true ∧
    registry.rows 18 j = permutationConjugateCode conjugator6 (C.rows (backward6 j)) :=
  (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 64) : Fin 64 :=
  (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 32 else 33) else (if i.val < 35 then 34 else 35)) else (if i.val < 38 then (if i.val < 37 then 36 else 37) else (if i.val < 39 then 38 else 39))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 40 else 41) else (if i.val < 43 then 42 else 43)) else (if i.val < 46 then (if i.val < 45 then 44 else 45) else (if i.val < 47 then 46 else 47)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 48 else 49) else (if i.val < 51 then 50 else 51)) else (if i.val < 54 then (if i.val < 53 then 52 else 53) else (if i.val < 55 then 54 else 55))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 56 else 57) else (if i.val < 59 then 58 else 59)) else (if i.val < 62 then (if i.val < 61 then 60 else 61) else (if i.val < 63 then 62 else 63))))))
private def backward7 (j : Fin 64) : Fin 64 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 32 else 33) else (if j.val < 35 then 34 else 35)) else (if j.val < 38 then (if j.val < 37 then 36 else 37) else (if j.val < 39 then 38 else 39))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 40 else 41) else (if j.val < 43 then 42 else 43)) else (if j.val < 46 then (if j.val < 45 then 44 else 45) else (if j.val < 47 then 46 else 47)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 48 else 49) else (if j.val < 51 then 50 else 51)) else (if j.val < 54 then (if j.val < 53 then 52 else 53) else (if j.val < 55 then 54 else 55))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 56 else 57) else (if j.val < 59 then 58 else 59)) else (if j.val < 62 then (if j.val < 61 then 60 else 61) else (if j.val < 63 then 62 else 63))))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 8)) i = true →
    registry.rows 24 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 8)) (backward7 j) = true ∧
    registry.rows 24 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem checked : ∀ bits : Fin 3 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 3 bits
  fin_cases b
  · intro _ _
    exact ⟨17,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (1 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨17,conjugator2,
      fun i hi => ⟨forward2 i,forward_checked2 i hi⟩,
      fun j => ⟨backward2 j,backward_checked2 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (3 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨17,conjugator4,
      fun i hi => ⟨forward4 i,forward_checked4 i hi⟩,
      fun j => ⟨backward4 j,backward_checked4 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (5 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨18,conjugator6,
      fun i hi => ⟨forward6 i,forward_checked6 i hi⟩,
      fun j => ⟨backward6 j,backward_checked6 j⟩⟩
  · intro _ _
    exact ⟨24,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T31.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T31.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T31

end
end

end

section

@[expose] public section

/-! All original index-two transitive children of b8_35, checked by generator bits. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryActionChildren8T35
open BinaryActionRegistry8
private def C := BinaryMenuCayley8T35.certificate
private def values (bits : Fin 3 → Bool) (i : Fin 128) : Bool :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2)) else (if i.val < 3 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2))) else (if i.val < 6 then (if i.val < 5 then (true == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 7 then ((true == bits 0) == bits 2) else (true == bits 2)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 11 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2))) else (if i.val < 14 then (if i.val < 13 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 15 then (true == bits 2) else ((true == bits 0) == bits 2))))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then true else (true == bits 0)) else (if i.val < 19 then (true == bits 0) else true)) else (if i.val < 22 then (if i.val < 21 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 23 then ((true == bits 0) == bits 1) else (true == bits 1)))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then (true == bits 0) else true) else (if i.val < 27 then true else (true == bits 0))) else (if i.val < 30 then (if i.val < 29 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 31 then (true == bits 1) else ((true == bits 0) == bits 1)))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then (true == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 35 then ((true == bits 0) == bits 2) else (true == bits 2))) else (if i.val < 38 then (if i.val < 37 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2)) else (if i.val < 39 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 43 then (true == bits 2) else ((true == bits 0) == bits 2))) else (if i.val < 46 then (if i.val < 45 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 47 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2))))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 51 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 54 then (if i.val < 53 then true else (true == bits 0)) else (if i.val < 55 then (true == bits 0) else true))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 59 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 62 then (if i.val < 61 then (true == bits 0) else true) else (if i.val < 63 then true else (true == bits 0))))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 67 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2))) else (if i.val < 70 then (if i.val < 69 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 71 then (true == bits 2) else ((true == bits 0) == bits 2)))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2)) else (if i.val < 75 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2))) else (if i.val < 78 then (if i.val < 77 then (true == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 79 then ((true == bits 0) == bits 2) else (true == bits 2))))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then (true == bits 0) else true) else (if i.val < 83 then true else (true == bits 0))) else (if i.val < 86 then (if i.val < 85 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 87 then (true == bits 1) else ((true == bits 0) == bits 1)))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then true else (true == bits 0)) else (if i.val < 91 then (true == bits 0) else true)) else (if i.val < 94 then (if i.val < 93 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 95 then ((true == bits 0) == bits 1) else (true == bits 1)))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then ((true == bits 0) == bits 2) else (true == bits 2)) else (if i.val < 99 then (true == bits 2) else ((true == bits 0) == bits 2))) else (if i.val < 102 then (if i.val < 101 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2)) else (if i.val < 103 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2)))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then (true == bits 2) else ((true == bits 0) == bits 2)) else (if i.val < 107 then ((true == bits 0) == bits 2) else (true == bits 2))) else (if i.val < 110 then (if i.val < 109 then ((true == bits 1) == bits 2) else (((true == bits 0) == bits 1) == bits 2)) else (if i.val < 111 then (((true == bits 0) == bits 1) == bits 2) else ((true == bits 1) == bits 2))))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then ((true == bits 0) == bits 1) else (true == bits 1)) else (if i.val < 115 then (true == bits 1) else ((true == bits 0) == bits 1))) else (if i.val < 118 then (if i.val < 117 then (true == bits 0) else true) else (if i.val < 119 then true else (true == bits 0)))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then (true == bits 1) else ((true == bits 0) == bits 1)) else (if i.val < 123 then ((true == bits 0) == bits 1) else (true == bits 1))) else (if i.val < 126 then (if i.val < 125 then true else (true == bits 0)) else (if i.val < 127 then (true == bits 0) else true)))))))
private def characters : BinaryRowCharacters C where
  values := values
  identity_eq := by decide +kernel
  parent_eq := by decide +kernel

private def conjugator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward0 (i : Fin 128) : Fin 64 :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 1)) else (if i.val < 6 then (if i.val < 5 then 0 else 2) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 4) else (if i.val < 11 then 5 else 0)) else (if i.val < 14 then (if i.val < 13 then 6 else 0) else (if i.val < 15 then 0 else 7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 0) else (if i.val < 19 then 0 else 9)) else (if i.val < 22 then (if i.val < 21 then 0 else 10) else (if i.val < 23 then 11 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 12) else (if i.val < 27 then 13 else 0)) else (if i.val < 30 then (if i.val < 29 then 14 else 0) else (if i.val < 31 then 0 else 15))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 16) else (if i.val < 35 then 17 else 0)) else (if i.val < 38 then (if i.val < 37 then 18 else 0) else (if i.val < 39 then 0 else 19))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 20 else 0) else (if i.val < 43 then 0 else 21)) else (if i.val < 46 then (if i.val < 45 then 0 else 22) else (if i.val < 47 then 23 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 24) else (if i.val < 51 then 25 else 0)) else (if i.val < 54 then (if i.val < 53 then 26 else 0) else (if i.val < 55 then 0 else 27))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 28 else 0) else (if i.val < 59 then 0 else 29)) else (if i.val < 62 then (if i.val < 61 then 0 else 30) else (if i.val < 63 then 31 else 0)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 0 else 32) else (if i.val < 67 then 33 else 0)) else (if i.val < 70 then (if i.val < 69 then 34 else 0) else (if i.val < 71 then 0 else 35))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 36 else 0) else (if i.val < 75 then 0 else 37)) else (if i.val < 78 then (if i.val < 77 then 0 else 38) else (if i.val < 79 then 39 else 0)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 0 else 40) else (if i.val < 83 then 41 else 0)) else (if i.val < 86 then (if i.val < 85 then 42 else 0) else (if i.val < 87 then 0 else 43))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 44 else 0) else (if i.val < 91 then 0 else 45)) else (if i.val < 94 then (if i.val < 93 then 0 else 46) else (if i.val < 95 then 47 else 0))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 48 else 0) else (if i.val < 99 then 0 else 49)) else (if i.val < 102 then (if i.val < 101 then 0 else 50) else (if i.val < 103 then 51 else 0))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 0 else 52) else (if i.val < 107 then 53 else 0)) else (if i.val < 110 then (if i.val < 109 then 54 else 0) else (if i.val < 111 then 0 else 55)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 56 else 0) else (if i.val < 115 then 0 else 57)) else (if i.val < 118 then (if i.val < 117 then 0 else 58) else (if i.val < 119 then 59 else 0))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 0 else 60) else (if i.val < 123 then 61 else 0)) else (if i.val < 126 then (if i.val < 125 then 62 else 0) else (if i.val < 127 then 0 else 63)))))))
private def backward0 (j : Fin 64) : Fin 128 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 3) else (if j.val < 3 then 5 else 6)) else (if j.val < 6 then (if j.val < 5 then 9 else 10) else (if j.val < 7 then 12 else 15))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 19) else (if j.val < 11 then 21 else 22)) else (if j.val < 14 then (if j.val < 13 then 25 else 26) else (if j.val < 15 then 28 else 31)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 33 else 34) else (if j.val < 19 then 36 else 39)) else (if j.val < 22 then (if j.val < 21 then 40 else 43) else (if j.val < 23 then 45 else 46))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 49 else 50) else (if j.val < 27 then 52 else 55)) else (if j.val < 30 then (if j.val < 29 then 56 else 59) else (if j.val < 31 then 61 else 62))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 65 else 66) else (if j.val < 35 then 68 else 71)) else (if j.val < 38 then (if j.val < 37 then 72 else 75) else (if j.val < 39 then 77 else 78))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 81 else 82) else (if j.val < 43 then 84 else 87)) else (if j.val < 46 then (if j.val < 45 then 88 else 91) else (if j.val < 47 then 93 else 94)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 96 else 99) else (if j.val < 51 then 101 else 102)) else (if j.val < 54 then (if j.val < 53 then 105 else 106) else (if j.val < 55 then 108 else 111))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 112 else 115) else (if j.val < 59 then 117 else 118)) else (if j.val < 62 then (if j.val < 61 then 121 else 122) else (if j.val < 63 then 124 else 127))))))
private theorem forward_checked0 : ∀ i,
    characters.values (binaryAssignment (0 : Fin 8)) i = true →
    registry.rows 19 (forward0 i) = permutationConjugateCode conjugator0 (C.rows i) :=
  (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))
private theorem backward_checked0 : ∀ j,
    characters.values (binaryAssignment (0 : Fin 8)) (backward0 j) = true ∧
    registry.rows 19 j = permutationConjugateCode conjugator0 (C.rows (backward0 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private def conjugator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward1 (i : Fin 128) : Fin 64 :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 0 else 0) else (if i.val < 7 then 0 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 5) else (if i.val < 11 then 6 else 7)) else (if i.val < 14 then (if i.val < 13 then 0 else 0) else (if i.val < 15 then 0 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 9) else (if i.val < 19 then 10 else 11)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12 else 13) else (if i.val < 27 then 14 else 15)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 0 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 0) else (if i.val < 35 then 0 else 0)) else (if i.val < 38 then (if i.val < 37 then 16 else 17) else (if i.val < 39 then 18 else 19))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 0) else (if i.val < 43 then 0 else 0)) else (if i.val < 46 then (if i.val < 45 then 20 else 21) else (if i.val < 47 then 22 else 23)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 0) else (if i.val < 51 then 0 else 0)) else (if i.val < 54 then (if i.val < 53 then 24 else 25) else (if i.val < 55 then 26 else 27))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 0) else (if i.val < 59 then 0 else 0)) else (if i.val < 62 then (if i.val < 61 then 28 else 29) else (if i.val < 63 then 30 else 31)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 32 else 33) else (if i.val < 67 then 34 else 35)) else (if i.val < 70 then (if i.val < 69 then 0 else 0) else (if i.val < 71 then 0 else 0))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 36 else 37) else (if i.val < 75 then 38 else 39)) else (if i.val < 78 then (if i.val < 77 then 0 else 0) else (if i.val < 79 then 0 else 0)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 40 else 41) else (if i.val < 83 then 42 else 43)) else (if i.val < 86 then (if i.val < 85 then 0 else 0) else (if i.val < 87 then 0 else 0))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 44 else 45) else (if i.val < 91 then 46 else 47)) else (if i.val < 94 then (if i.val < 93 then 0 else 0) else (if i.val < 95 then 0 else 0))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 0 else 0) else (if i.val < 99 then 0 else 0)) else (if i.val < 102 then (if i.val < 101 then 48 else 49) else (if i.val < 103 then 50 else 51))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 0 else 0) else (if i.val < 107 then 0 else 0)) else (if i.val < 110 then (if i.val < 109 then 52 else 53) else (if i.val < 111 then 54 else 55)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 0 else 0) else (if i.val < 115 then 0 else 0)) else (if i.val < 118 then (if i.val < 117 then 56 else 57) else (if i.val < 119 then 58 else 59))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 0 else 0) else (if i.val < 123 then 0 else 0)) else (if i.val < 126 then (if i.val < 125 then 60 else 61) else (if i.val < 127 then 62 else 63)))))))
private def backward1 (j : Fin 64) : Fin 128 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 8 else 9) else (if j.val < 7 then 10 else 11))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 17) else (if j.val < 11 then 18 else 19)) else (if j.val < 14 then (if j.val < 13 then 24 else 25) else (if j.val < 15 then 26 else 27)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 36 else 37) else (if j.val < 19 then 38 else 39)) else (if j.val < 22 then (if j.val < 21 then 44 else 45) else (if j.val < 23 then 46 else 47))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 52 else 53) else (if j.val < 27 then 54 else 55)) else (if j.val < 30 then (if j.val < 29 then 60 else 61) else (if j.val < 31 then 62 else 63))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 64 else 65) else (if j.val < 35 then 66 else 67)) else (if j.val < 38 then (if j.val < 37 then 72 else 73) else (if j.val < 39 then 74 else 75))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 80 else 81) else (if j.val < 43 then 82 else 83)) else (if j.val < 46 then (if j.val < 45 then 88 else 89) else (if j.val < 47 then 90 else 91)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 100 else 101) else (if j.val < 51 then 102 else 103)) else (if j.val < 54 then (if j.val < 53 then 108 else 109) else (if j.val < 55 then 110 else 111))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 116 else 117) else (if j.val < 59 then 118 else 119)) else (if j.val < 62 then (if j.val < 61 then 124 else 125) else (if j.val < 63 then 126 else 127))))))
private theorem forward_checked1 : ∀ i,
    characters.values (binaryAssignment (1 : Fin 8)) i = true →
    registry.rows 24 (forward1 i) = permutationConjugateCode conjugator1 (C.rows i) :=
  (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))
private theorem backward_checked1 : ∀ j,
    characters.values (binaryAssignment (1 : Fin 8)) (backward1 j) = true ∧
    registry.rows 24 j = permutationConjugateCode conjugator1 (C.rows (backward1 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private def conjugator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward2 (i : Fin 128) : Fin 64 :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 2) else (if i.val < 7 then 3 else 0))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 0 else 5)) else (if i.val < 14 then (if i.val < 13 then 6 else 0) else (if i.val < 15 then 0 else 7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 0) else (if i.val < 19 then 0 else 9)) else (if i.val < 22 then (if i.val < 21 then 10 else 0) else (if i.val < 23 then 0 else 11))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 12) else (if i.val < 27 then 13 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 14) else (if i.val < 31 then 15 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 0 else 16) else (if i.val < 35 then 17 else 0)) else (if i.val < 38 then (if i.val < 37 then 0 else 18) else (if i.val < 39 then 19 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 20 else 0) else (if i.val < 43 then 0 else 21)) else (if i.val < 46 then (if i.val < 45 then 22 else 0) else (if i.val < 47 then 0 else 23)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 24 else 0) else (if i.val < 51 then 0 else 25)) else (if i.val < 54 then (if i.val < 53 then 26 else 0) else (if i.val < 55 then 0 else 27))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 28) else (if i.val < 59 then 29 else 0)) else (if i.val < 62 then (if i.val < 61 then 0 else 30) else (if i.val < 63 then 31 else 0)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 32 else 0) else (if i.val < 67 then 0 else 33)) else (if i.val < 70 then (if i.val < 69 then 34 else 0) else (if i.val < 71 then 0 else 35))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 0 else 36) else (if i.val < 75 then 37 else 0)) else (if i.val < 78 then (if i.val < 77 then 0 else 38) else (if i.val < 79 then 39 else 0)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 0 else 40) else (if i.val < 83 then 41 else 0)) else (if i.val < 86 then (if i.val < 85 then 0 else 42) else (if i.val < 87 then 43 else 0))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 44 else 0) else (if i.val < 91 then 0 else 45)) else (if i.val < 94 then (if i.val < 93 then 46 else 0) else (if i.val < 95 then 0 else 47))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 48 else 0) else (if i.val < 99 then 0 else 49)) else (if i.val < 102 then (if i.val < 101 then 50 else 0) else (if i.val < 103 then 0 else 51))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 0 else 52) else (if i.val < 107 then 53 else 0)) else (if i.val < 110 then (if i.val < 109 then 0 else 54) else (if i.val < 111 then 55 else 0)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 0 else 56) else (if i.val < 115 then 57 else 0)) else (if i.val < 118 then (if i.val < 117 then 0 else 58) else (if i.val < 119 then 59 else 0))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 60 else 0) else (if i.val < 123 then 0 else 61)) else (if i.val < 126 then (if i.val < 125 then 62 else 0) else (if i.val < 127 then 0 else 63)))))))
private def backward2 (j : Fin 64) : Fin 128 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 1 else 2) else (if j.val < 3 then 5 else 6)) else (if j.val < 6 then (if j.val < 5 then 8 else 11) else (if j.val < 7 then 12 else 15))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 19) else (if j.val < 11 then 20 else 23)) else (if j.val < 14 then (if j.val < 13 then 25 else 26) else (if j.val < 15 then 29 else 30)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 33 else 34) else (if j.val < 19 then 37 else 38)) else (if j.val < 22 then (if j.val < 21 then 40 else 43) else (if j.val < 23 then 44 else 47))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 48 else 51) else (if j.val < 27 then 52 else 55)) else (if j.val < 30 then (if j.val < 29 then 57 else 58) else (if j.val < 31 then 61 else 62))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 64 else 67) else (if j.val < 35 then 68 else 71)) else (if j.val < 38 then (if j.val < 37 then 73 else 74) else (if j.val < 39 then 77 else 78))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 81 else 82) else (if j.val < 43 then 85 else 86)) else (if j.val < 46 then (if j.val < 45 then 88 else 91) else (if j.val < 47 then 92 else 95)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 96 else 99) else (if j.val < 51 then 100 else 103)) else (if j.val < 54 then (if j.val < 53 then 105 else 106) else (if j.val < 55 then 109 else 110))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 113 else 114) else (if j.val < 59 then 117 else 118)) else (if j.val < 62 then (if j.val < 61 then 120 else 123) else (if j.val < 63 then 124 else 127))))))
private theorem forward_checked2 : ∀ i,
    characters.values (binaryAssignment (2 : Fin 8)) i = true →
    registry.rows 21 (forward2 i) = permutationConjugateCode conjugator2 (C.rows i) :=
  (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))
private theorem backward_checked2 : ∀ j,
    characters.values (binaryAssignment (2 : Fin 8)) (backward2 j) = true ∧
    registry.rows 21 j = permutationConjugateCode conjugator2 (C.rows (backward2 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private def conjugator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward4 (i : Fin 128) : Fin 64 :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 1 else 0)) else (if i.val < 6 then (if i.val < 5 then 2 else 0) else (if i.val < 7 then 0 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 4 else 0) else (if i.val < 11 then 0 else 5)) else (if i.val < 14 then (if i.val < 13 then 0 else 6) else (if i.val < 15 then 7 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 0) else (if i.val < 19 then 0 else 9)) else (if i.val < 22 then (if i.val < 21 then 0 else 10) else (if i.val < 23 then 11 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 12) else (if i.val < 27 then 13 else 0)) else (if i.val < 30 then (if i.val < 29 then 14 else 0) else (if i.val < 31 then 0 else 15))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 16 else 0) else (if i.val < 35 then 0 else 17)) else (if i.val < 38 then (if i.val < 37 then 0 else 18) else (if i.val < 39 then 19 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 20) else (if i.val < 43 then 21 else 0)) else (if i.val < 46 then (if i.val < 45 then 22 else 0) else (if i.val < 47 then 0 else 23)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 24) else (if i.val < 51 then 25 else 0)) else (if i.val < 54 then (if i.val < 53 then 26 else 0) else (if i.val < 55 then 0 else 27))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 28 else 0) else (if i.val < 59 then 0 else 29)) else (if i.val < 62 then (if i.val < 61 then 0 else 30) else (if i.val < 63 then 31 else 0)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 32 else 0) else (if i.val < 67 then 0 else 33)) else (if i.val < 70 then (if i.val < 69 then 0 else 34) else (if i.val < 71 then 35 else 0))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 0 else 36) else (if i.val < 75 then 37 else 0)) else (if i.val < 78 then (if i.val < 77 then 38 else 0) else (if i.val < 79 then 0 else 39)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 0 else 40) else (if i.val < 83 then 41 else 0)) else (if i.val < 86 then (if i.val < 85 then 42 else 0) else (if i.val < 87 then 0 else 43))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 44 else 0) else (if i.val < 91 then 0 else 45)) else (if i.val < 94 then (if i.val < 93 then 0 else 46) else (if i.val < 95 then 47 else 0))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 0 else 48) else (if i.val < 99 then 49 else 0)) else (if i.val < 102 then (if i.val < 101 then 50 else 0) else (if i.val < 103 then 0 else 51))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 52 else 0) else (if i.val < 107 then 0 else 53)) else (if i.val < 110 then (if i.val < 109 then 0 else 54) else (if i.val < 111 then 55 else 0)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 56 else 0) else (if i.val < 115 then 0 else 57)) else (if i.val < 118 then (if i.val < 117 then 0 else 58) else (if i.val < 119 then 59 else 0))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 0 else 60) else (if i.val < 123 then 61 else 0)) else (if i.val < 126 then (if i.val < 125 then 62 else 0) else (if i.val < 127 then 0 else 63)))))))
private def backward4 (j : Fin 64) : Fin 128 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 1 else 2) else (if j.val < 3 then 4 else 7)) else (if j.val < 6 then (if j.val < 5 then 8 else 11) else (if j.val < 7 then 13 else 14))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 19) else (if j.val < 11 then 21 else 22)) else (if j.val < 14 then (if j.val < 13 then 25 else 26) else (if j.val < 15 then 28 else 31)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 32 else 35) else (if j.val < 19 then 37 else 38)) else (if j.val < 22 then (if j.val < 21 then 41 else 42) else (if j.val < 23 then 44 else 47))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 49 else 50) else (if j.val < 27 then 52 else 55)) else (if j.val < 30 then (if j.val < 29 then 56 else 59) else (if j.val < 31 then 61 else 62))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 64 else 67) else (if j.val < 35 then 69 else 70)) else (if j.val < 38 then (if j.val < 37 then 73 else 74) else (if j.val < 39 then 76 else 79))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 81 else 82) else (if j.val < 43 then 84 else 87)) else (if j.val < 46 then (if j.val < 45 then 88 else 91) else (if j.val < 47 then 93 else 94)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 97 else 98) else (if j.val < 51 then 100 else 103)) else (if j.val < 54 then (if j.val < 53 then 104 else 107) else (if j.val < 55 then 109 else 110))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 112 else 115) else (if j.val < 59 then 117 else 118)) else (if j.val < 62 then (if j.val < 61 then 121 else 122) else (if j.val < 63 then 124 else 127))))))
private theorem forward_checked4 : ∀ i,
    characters.values (binaryAssignment (4 : Fin 8)) i = true →
    registry.rows 23 (forward4 i) = permutationConjugateCode conjugator4 (C.rows i) :=
  (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))
private theorem backward_checked4 : ∀ j,
    characters.values (binaryAssignment (4 : Fin 8)) (backward4 j) = true ∧
    registry.rows 23 j = permutationConjugateCode conjugator4 (C.rows (backward4 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private def conjugator5 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward5 (i : Fin 128) : Fin 64 :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 0) else (if i.val < 3 then 0 else 0)) else (if i.val < 6 then (if i.val < 5 then 0 else 1) else (if i.val < 7 then 2 else 3))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 0) else (if i.val < 11 then 0 else 0)) else (if i.val < 14 then (if i.val < 13 then 4 else 5) else (if i.val < 15 then 6 else 7)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 8 else 9) else (if i.val < 19 then 10 else 11)) else (if i.val < 22 then (if i.val < 21 then 0 else 0) else (if i.val < 23 then 0 else 0))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 12 else 13) else (if i.val < 27 then 14 else 15)) else (if i.val < 30 then (if i.val < 29 then 0 else 0) else (if i.val < 31 then 0 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 16 else 17) else (if i.val < 35 then 18 else 19)) else (if i.val < 38 then (if i.val < 37 then 0 else 0) else (if i.val < 39 then 0 else 0))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 20 else 21) else (if i.val < 43 then 22 else 23)) else (if i.val < 46 then (if i.val < 45 then 0 else 0) else (if i.val < 47 then 0 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 0 else 0) else (if i.val < 51 then 0 else 0)) else (if i.val < 54 then (if i.val < 53 then 24 else 25) else (if i.val < 55 then 26 else 27))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 0) else (if i.val < 59 then 0 else 0)) else (if i.val < 62 then (if i.val < 61 then 28 else 29) else (if i.val < 63 then 30 else 31)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 0 else 0) else (if i.val < 67 then 0 else 0)) else (if i.val < 70 then (if i.val < 69 then 32 else 33) else (if i.val < 71 then 34 else 35))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 0 else 0) else (if i.val < 75 then 0 else 0)) else (if i.val < 78 then (if i.val < 77 then 36 else 37) else (if i.val < 79 then 38 else 39)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 40 else 41) else (if i.val < 83 then 42 else 43)) else (if i.val < 86 then (if i.val < 85 then 0 else 0) else (if i.val < 87 then 0 else 0))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 44 else 45) else (if i.val < 91 then 46 else 47)) else (if i.val < 94 then (if i.val < 93 then 0 else 0) else (if i.val < 95 then 0 else 0))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 48 else 49) else (if i.val < 99 then 50 else 51)) else (if i.val < 102 then (if i.val < 101 then 0 else 0) else (if i.val < 103 then 0 else 0))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 52 else 53) else (if i.val < 107 then 54 else 55)) else (if i.val < 110 then (if i.val < 109 then 0 else 0) else (if i.val < 111 then 0 else 0)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 0 else 0) else (if i.val < 115 then 0 else 0)) else (if i.val < 118 then (if i.val < 117 then 56 else 57) else (if i.val < 119 then 58 else 59))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 0 else 0) else (if i.val < 123 then 0 else 0)) else (if i.val < 126 then (if i.val < 125 then 60 else 61) else (if i.val < 127 then 62 else 63)))))))
private def backward5 (j : Fin 64) : Fin 128 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 4 else 5) else (if j.val < 3 then 6 else 7)) else (if j.val < 6 then (if j.val < 5 then 12 else 13) else (if j.val < 7 then 14 else 15))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 16 else 17) else (if j.val < 11 then 18 else 19)) else (if j.val < 14 then (if j.val < 13 then 24 else 25) else (if j.val < 15 then 26 else 27)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 32 else 33) else (if j.val < 19 then 34 else 35)) else (if j.val < 22 then (if j.val < 21 then 40 else 41) else (if j.val < 23 then 42 else 43))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 52 else 53) else (if j.val < 27 then 54 else 55)) else (if j.val < 30 then (if j.val < 29 then 60 else 61) else (if j.val < 31 then 62 else 63))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 68 else 69) else (if j.val < 35 then 70 else 71)) else (if j.val < 38 then (if j.val < 37 then 76 else 77) else (if j.val < 39 then 78 else 79))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 80 else 81) else (if j.val < 43 then 82 else 83)) else (if j.val < 46 then (if j.val < 45 then 88 else 89) else (if j.val < 47 then 90 else 91)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 96 else 97) else (if j.val < 51 then 98 else 99)) else (if j.val < 54 then (if j.val < 53 then 104 else 105) else (if j.val < 55 then 106 else 107))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 116 else 117) else (if j.val < 59 then 118 else 119)) else (if j.val < 62 then (if j.val < 61 then 124 else 125) else (if j.val < 63 then 126 else 127))))))
private theorem forward_checked5 : ∀ i,
    characters.values (binaryAssignment (5 : Fin 8)) i = true →
    registry.rows 20 (forward5 i) = permutationConjugateCode conjugator5 (C.rows i) :=
  (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))
private theorem backward_checked5 : ∀ j,
    characters.values (binaryAssignment (5 : Fin 8)) (backward5 j) = true ∧
    registry.rows 20 j = permutationConjugateCode conjugator5 (C.rows (backward5 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private def conjugator6 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,3,1,4,2,5,7,6] : Array (Fin 8))[x.val]!
  invFun x := (#[0,2,4,1,3,5,7,6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward6 (i : Fin 128) : Fin 64 :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 24 else 0) else (if i.val < 3 then 0 else 25)) else (if i.val < 6 then (if i.val < 5 then 32 else 0) else (if i.val < 7 then 0 else 33))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 0 else 40) else (if i.val < 11 then 41 else 0)) else (if i.val < 14 then (if i.val < 13 then 0 else 48) else (if i.val < 15 then 49 else 0)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 0 else 0) else (if i.val < 19 then 0 else 1)) else (if i.val < 22 then (if i.val < 21 then 8 else 0) else (if i.val < 23 then 0 else 9))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 0 else 16) else (if i.val < 27 then 17 else 0)) else (if i.val < 30 then (if i.val < 29 then 0 else 56) else (if i.val < 31 then 57 else 0))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 26 else 0) else (if i.val < 35 then 0 else 27)) else (if i.val < 38 then (if i.val < 37 then 34 else 0) else (if i.val < 39 then 0 else 35))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 0 else 42) else (if i.val < 43 then 43 else 0)) else (if i.val < 46 then (if i.val < 45 then 0 else 50) else (if i.val < 47 then 51 else 0)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 2 else 0) else (if i.val < 51 then 0 else 3)) else (if i.val < 54 then (if i.val < 53 then 10 else 0) else (if i.val < 55 then 0 else 11))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 0 else 18) else (if i.val < 59 then 19 else 0)) else (if i.val < 62 then (if i.val < 61 then 0 else 58) else (if i.val < 63 then 59 else 0)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 0 else 28) else (if i.val < 67 then 29 else 0)) else (if i.val < 70 then (if i.val < 69 then 0 else 36) else (if i.val < 71 then 37 else 0))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 44 else 0) else (if i.val < 75 then 0 else 45)) else (if i.val < 78 then (if i.val < 77 then 52 else 0) else (if i.val < 79 then 0 else 53)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 0 else 4) else (if i.val < 83 then 5 else 0)) else (if i.val < 86 then (if i.val < 85 then 0 else 12) else (if i.val < 87 then 13 else 0))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 20 else 0) else (if i.val < 91 then 0 else 21)) else (if i.val < 94 then (if i.val < 93 then 60 else 0) else (if i.val < 95 then 0 else 61))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 0 else 30) else (if i.val < 99 then 31 else 0)) else (if i.val < 102 then (if i.val < 101 then 0 else 38) else (if i.val < 103 then 39 else 0))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 46 else 0) else (if i.val < 107 then 0 else 47)) else (if i.val < 110 then (if i.val < 109 then 54 else 0) else (if i.val < 111 then 0 else 55)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 0 else 6) else (if i.val < 115 then 7 else 0)) else (if i.val < 118 then (if i.val < 117 then 0 else 14) else (if i.val < 119 then 15 else 0))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 22 else 0) else (if i.val < 123 then 0 else 23)) else (if i.val < 126 then (if i.val < 125 then 62 else 0) else (if i.val < 127 then 0 else 63)))))))
private def backward6 (j : Fin 64) : Fin 128 :=
  (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 16 else 19) else (if j.val < 3 then 48 else 51)) else (if j.val < 6 then (if j.val < 5 then 81 else 82) else (if j.val < 7 then 113 else 114))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 20 else 23) else (if j.val < 11 then 52 else 55)) else (if j.val < 14 then (if j.val < 13 then 85 else 86) else (if j.val < 15 then 117 else 118)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 25 else 26) else (if j.val < 19 then 57 else 58)) else (if j.val < 22 then (if j.val < 21 then 88 else 91) else (if j.val < 23 then 120 else 123))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 0 else 3) else (if j.val < 27 then 32 else 35)) else (if j.val < 30 then (if j.val < 29 then 65 else 66) else (if j.val < 31 then 97 else 98))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 4 else 7) else (if j.val < 35 then 36 else 39)) else (if j.val < 38 then (if j.val < 37 then 69 else 70) else (if j.val < 39 then 101 else 102))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 9 else 10) else (if j.val < 43 then 41 else 42)) else (if j.val < 46 then (if j.val < 45 then 72 else 75) else (if j.val < 47 then 104 else 107)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 13 else 14) else (if j.val < 51 then 45 else 46)) else (if j.val < 54 then (if j.val < 53 then 76 else 79) else (if j.val < 55 then 108 else 111))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 29 else 30) else (if j.val < 59 then 61 else 62)) else (if j.val < 62 then (if j.val < 61 then 92 else 95) else (if j.val < 63 then 124 else 127))))))
private theorem forward_checked6 : ∀ i,
    characters.values (binaryAssignment (6 : Fin 8)) i = true →
    registry.rows 22 (forward6 i) = permutationConjugateCode conjugator6 (C.rows i) :=
  (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))
private theorem backward_checked6 : ∀ j,
    characters.values (binaryAssignment (6 : Fin 8)) (backward6 j) = true ∧
    registry.rows 22 j = permutationConjugateCode conjugator6 (C.rows (backward6 j)) :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private def conjugator7 : Equiv.Perm (Fin 8) where
  toFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[0,1,2,3,4,5,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forward7 (i : Fin 128) : Fin 128 :=
  (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 1) else (if i.val < 3 then 2 else 3)) else (if i.val < 6 then (if i.val < 5 then 4 else 5) else (if i.val < 7 then 6 else 7))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 8 else 9) else (if i.val < 11 then 10 else 11)) else (if i.val < 14 then (if i.val < 13 then 12 else 13) else (if i.val < 15 then 14 else 15)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 16 else 17) else (if i.val < 19 then 18 else 19)) else (if i.val < 22 then (if i.val < 21 then 20 else 21) else (if i.val < 23 then 22 else 23))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 24 else 25) else (if i.val < 27 then 26 else 27)) else (if i.val < 30 then (if i.val < 29 then 28 else 29) else (if i.val < 31 then 30 else 31))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 32 else 33) else (if i.val < 35 then 34 else 35)) else (if i.val < 38 then (if i.val < 37 then 36 else 37) else (if i.val < 39 then 38 else 39))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 40 else 41) else (if i.val < 43 then 42 else 43)) else (if i.val < 46 then (if i.val < 45 then 44 else 45) else (if i.val < 47 then 46 else 47)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 48 else 49) else (if i.val < 51 then 50 else 51)) else (if i.val < 54 then (if i.val < 53 then 52 else 53) else (if i.val < 55 then 54 else 55))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 56 else 57) else (if i.val < 59 then 58 else 59)) else (if i.val < 62 then (if i.val < 61 then 60 else 61) else (if i.val < 63 then 62 else 63)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 64 else 65) else (if i.val < 67 then 66 else 67)) else (if i.val < 70 then (if i.val < 69 then 68 else 69) else (if i.val < 71 then 70 else 71))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 72 else 73) else (if i.val < 75 then 74 else 75)) else (if i.val < 78 then (if i.val < 77 then 76 else 77) else (if i.val < 79 then 78 else 79)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 80 else 81) else (if i.val < 83 then 82 else 83)) else (if i.val < 86 then (if i.val < 85 then 84 else 85) else (if i.val < 87 then 86 else 87))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 88 else 89) else (if i.val < 91 then 90 else 91)) else (if i.val < 94 then (if i.val < 93 then 92 else 93) else (if i.val < 95 then 94 else 95))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 96 else 97) else (if i.val < 99 then 98 else 99)) else (if i.val < 102 then (if i.val < 101 then 100 else 101) else (if i.val < 103 then 102 else 103))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 104 else 105) else (if i.val < 107 then 106 else 107)) else (if i.val < 110 then (if i.val < 109 then 108 else 109) else (if i.val < 111 then 110 else 111)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 112 else 113) else (if i.val < 115 then 114 else 115)) else (if i.val < 118 then (if i.val < 117 then 116 else 117) else (if i.val < 119 then 118 else 119))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 120 else 121) else (if i.val < 123 then 122 else 123)) else (if i.val < 126 then (if i.val < 125 then 124 else 125) else (if i.val < 127 then 126 else 127)))))))
private def backward7 (j : Fin 128) : Fin 128 :=
  (if j.val < 64 then (if j.val < 32 then (if j.val < 16 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then 0 else 1) else (if j.val < 3 then 2 else 3)) else (if j.val < 6 then (if j.val < 5 then 4 else 5) else (if j.val < 7 then 6 else 7))) else (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then 8 else 9) else (if j.val < 11 then 10 else 11)) else (if j.val < 14 then (if j.val < 13 then 12 else 13) else (if j.val < 15 then 14 else 15)))) else (if j.val < 24 then (if j.val < 20 then (if j.val < 18 then (if j.val < 17 then 16 else 17) else (if j.val < 19 then 18 else 19)) else (if j.val < 22 then (if j.val < 21 then 20 else 21) else (if j.val < 23 then 22 else 23))) else (if j.val < 28 then (if j.val < 26 then (if j.val < 25 then 24 else 25) else (if j.val < 27 then 26 else 27)) else (if j.val < 30 then (if j.val < 29 then 28 else 29) else (if j.val < 31 then 30 else 31))))) else (if j.val < 48 then (if j.val < 40 then (if j.val < 36 then (if j.val < 34 then (if j.val < 33 then 32 else 33) else (if j.val < 35 then 34 else 35)) else (if j.val < 38 then (if j.val < 37 then 36 else 37) else (if j.val < 39 then 38 else 39))) else (if j.val < 44 then (if j.val < 42 then (if j.val < 41 then 40 else 41) else (if j.val < 43 then 42 else 43)) else (if j.val < 46 then (if j.val < 45 then 44 else 45) else (if j.val < 47 then 46 else 47)))) else (if j.val < 56 then (if j.val < 52 then (if j.val < 50 then (if j.val < 49 then 48 else 49) else (if j.val < 51 then 50 else 51)) else (if j.val < 54 then (if j.val < 53 then 52 else 53) else (if j.val < 55 then 54 else 55))) else (if j.val < 60 then (if j.val < 58 then (if j.val < 57 then 56 else 57) else (if j.val < 59 then 58 else 59)) else (if j.val < 62 then (if j.val < 61 then 60 else 61) else (if j.val < 63 then 62 else 63)))))) else (if j.val < 96 then (if j.val < 80 then (if j.val < 72 then (if j.val < 68 then (if j.val < 66 then (if j.val < 65 then 64 else 65) else (if j.val < 67 then 66 else 67)) else (if j.val < 70 then (if j.val < 69 then 68 else 69) else (if j.val < 71 then 70 else 71))) else (if j.val < 76 then (if j.val < 74 then (if j.val < 73 then 72 else 73) else (if j.val < 75 then 74 else 75)) else (if j.val < 78 then (if j.val < 77 then 76 else 77) else (if j.val < 79 then 78 else 79)))) else (if j.val < 88 then (if j.val < 84 then (if j.val < 82 then (if j.val < 81 then 80 else 81) else (if j.val < 83 then 82 else 83)) else (if j.val < 86 then (if j.val < 85 then 84 else 85) else (if j.val < 87 then 86 else 87))) else (if j.val < 92 then (if j.val < 90 then (if j.val < 89 then 88 else 89) else (if j.val < 91 then 90 else 91)) else (if j.val < 94 then (if j.val < 93 then 92 else 93) else (if j.val < 95 then 94 else 95))))) else (if j.val < 112 then (if j.val < 104 then (if j.val < 100 then (if j.val < 98 then (if j.val < 97 then 96 else 97) else (if j.val < 99 then 98 else 99)) else (if j.val < 102 then (if j.val < 101 then 100 else 101) else (if j.val < 103 then 102 else 103))) else (if j.val < 108 then (if j.val < 106 then (if j.val < 105 then 104 else 105) else (if j.val < 107 then 106 else 107)) else (if j.val < 110 then (if j.val < 109 then 108 else 109) else (if j.val < 111 then 110 else 111)))) else (if j.val < 120 then (if j.val < 116 then (if j.val < 114 then (if j.val < 113 then 112 else 113) else (if j.val < 115 then 114 else 115)) else (if j.val < 118 then (if j.val < 117 then 116 else 117) else (if j.val < 119 then 118 else 119))) else (if j.val < 124 then (if j.val < 122 then (if j.val < 121 then 120 else 121) else (if j.val < 123 then 122 else 123)) else (if j.val < 126 then (if j.val < 125 then 124 else 125) else (if j.val < 127 then 126 else 127)))))))
private theorem forward_checked7 : ∀ i,
    characters.values (binaryAssignment (7 : Fin 8)) i = true →
    registry.rows 25 (forward7 i) = permutationConjugateCode conjugator7 (C.rows i) :=
  (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))
private theorem backward_checked7 : ∀ j,
    characters.values (binaryAssignment (7 : Fin 8)) (backward7 j) = true ∧
    registry.rows 25 j = permutationConjugateCode conjugator7 (C.rows (backward7 j)) :=
  (Fin.addCases (m := 64) (n := 64) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))) (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel))))

private theorem checked : ∀ bits : Fin 3 → Bool,
    (∀ i j, characters.values bits (C.next i j) = (characters.values bits i == bits j)) →
    (∀ y : Fin 8, ∃ i, characters.values bits i = true ∧ encodedRowAction C i 0 = y) →
    ∃ k, ∃ g : Equiv.Perm (Fin 8),
      (∀ i, characters.values bits i = true →
        ∃ j, registry.rows k j = permutationConjugateCode g (C.rows i)) ∧
      (∀ j, ∃ i, characters.values bits i = true ∧
        registry.rows k j = permutationConjugateCode g (C.rows i)) := by
  intro bits
  obtain ⟨b,rfl⟩ := binaryAssignment_surjective 3 bits
  fin_cases b
  · intro _ _
    exact ⟨19,conjugator0,
      fun i hi => ⟨forward0 i,forward_checked0 i hi⟩,
      fun j => ⟨backward0 j,backward_checked0 j⟩⟩
  · intro _ _
    exact ⟨24,conjugator1,
      fun i hi => ⟨forward1 i,forward_checked1 i hi⟩,
      fun j => ⟨backward1 j,backward_checked1 j⟩⟩
  · intro _ _
    exact ⟨21,conjugator2,
      fun i hi => ⟨forward2 i,forward_checked2 i hi⟩,
      fun j => ⟨backward2 j,backward_checked2 j⟩⟩
  · intro _ ht
    exact False.elim ((show ¬(∀ y : Fin 8, ∃ i,
      characters.values (binaryAssignment (3 : Fin 8)) i = true ∧
        encodedRowAction C i 0 = y) from by decide +kernel) ht)
  · intro _ _
    exact ⟨23,conjugator4,
      fun i hi => ⟨forward4 i,forward_checked4 i hi⟩,
      fun j => ⟨backward4 j,backward_checked4 j⟩⟩
  · intro _ _
    exact ⟨20,conjugator5,
      fun i hi => ⟨forward5 i,forward_checked5 i hi⟩,
      fun j => ⟨backward5 j,backward_checked5 j⟩⟩
  · intro _ _
    exact ⟨22,conjugator6,
      fun i hi => ⟨forward6 i,forward_checked6 i hi⟩,
      fun j => ⟨backward6 j,backward_checked6 j⟩⟩
  · intro _ _
    exact ⟨25,conjugator7,
      fun i hi => ⟨forward7 i,forward_checked7 i hi⟩,
      fun j => ⟨backward7 j,backward_checked7 j⟩⟩

/-- Complete literal transitive index-two child coverage for this original action. -/
theorem children (K : Subgroup (Equiv.Perm (Fin 8)))
    (hle : K ≤ Subgroup.closure (Set.range BinaryMenuCayley8T35.generators))
    (hindex : K.relIndex (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)) = 2)
    (ht : PermutationSubgroupTransitive K) : ActionRegistryCovered actions K :=
  binary_character_registry_children C characters actions registry 0 checked K hle hindex ht

end SymmetricSubgroupAsymptotics.BinaryActionChildren8T35

end
end

end
