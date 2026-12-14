import SymmetricSubgroupAsymptotics.Binary.Seeds.S8SeedLowModels
import SymmetricSubgroupAsymptotics.Binary.FiniteNormalizerPElementExtension
section

/-! The join of the two actual low rows contains an ordinary-word
certified larger binary subgroup. No exact join order is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed4LowJoin2_6Escape
open S8Seed4LeftCosets S8Seed4LowModels FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![4, 5, 6, 1, 2, 7, 0, 3]
  invFun := ![6, 3, 4, 7, 0, 1, 2, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators (k : Fin 6) : Ambient :=
  Fin.addCases (m := 3) (n := 3) (S8Seed4LowModels.generators 2) (S8Seed4LowModels.generators 6) k

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T4.generators BinaryMenuCayley8T4.generators where
  forward := {
    words := ![(.generator 0), (.mul (.generator 0) (.mul (.generator 0) (.generator 1)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.mul (.generator 0) (.mul (.generator 0) (.generator 1)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem normalizes_seed : extensionElement ∈ Subgroup.normalizer H := by
  apply Subgroup.mem_normalizer_iff_conj_image_eq.mpr
  exact congrArg (fun K : Subgroup Ambient => (K : Set Ambient))
    normalizerCertificate.map_closure_eq

theorem power_eq_one : extensionElement ^ (2 ^ 3) = 1 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T4.generators)
  rw [BinaryMenuCayley8T4.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.mul (.generator 1) (.generator 0))))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem source_mem_join (k : Fin 6) : sourceGenerators k ∈ rows 2 ⊔ rows 6 := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ k
  · intro j
    simp only [sourceGenerators, Fin.addCases_left]
    exact (show rows 2 ≤ rows 2 ⊔ rows 6 from le_sup_left)
      (Subgroup.subset_closure (Set.mem_range_self j))
  · intro j
    simp only [sourceGenerators, Fin.addCases_right]
    exact (show rows 6 ≤ rows 2 ⊔ rows 6 from le_sup_right)
      (Subgroup.subset_closure (Set.mem_range_self j))

theorem element_mem_join : extensionElement ∈ rows 2 ⊔ rows 6 := by
  rw [← inclusion_equation]
  have hle : Subgroup.closure (Set.range sourceGenerators) ≤ rows 2 ⊔ rows 6 := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro g ⟨k, rfl⟩
    exact source_mem_join k
  exact hle (inclusionWord.eval_mem_closure sourceGenerators)

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 3) BinaryMenuCayley8T4.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 8 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T4.generators)) < _ at h
  rw [BinaryMenuCayley8T4.exact_card] at h
  exact h

theorem extended_le_join : extendedSeed ≤ rows 2 ⊔ rows 6 :=
  extension_le H _ ((seed_le 2).trans le_sup_left) extensionElement element_mem_join

end SymmetricSubgroupAsymptotics.S8Seed4LowJoin2_6Escape
end

end

section

/-! The join of the two actual low rows contains an ordinary-word
certified larger binary subgroup. No exact join order is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed4LowJoin4_8Escape
open S8Seed4LeftCosets S8Seed4LowModels FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![3, 4, 5, 2, 7, 0, 1, 6]
  invFun := ![5, 6, 3, 0, 1, 2, 7, 4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators (k : Fin 6) : Ambient :=
  Fin.addCases (m := 3) (n := 3) (S8Seed4LowModels.generators 4) (S8Seed4LowModels.generators 8) k

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T4.generators BinaryMenuCayley8T4.generators where
  forward := {
    words := ![(.generator 0), (.mul (.generator 0) (.mul (.generator 0) (.generator 1)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.mul (.generator 0) (.mul (.generator 0) (.generator 1)))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem normalizes_seed : extensionElement ∈ Subgroup.normalizer H := by
  apply Subgroup.mem_normalizer_iff_conj_image_eq.mpr
  exact congrArg (fun K : Subgroup Ambient => (K : Set Ambient))
    normalizerCertificate.map_closure_eq

theorem power_eq_one : extensionElement ^ (2 ^ 3) = 1 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T4.generators)
  rw [BinaryMenuCayley8T4.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.mul (.generator 1) (.generator 0))))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem source_mem_join (k : Fin 6) : sourceGenerators k ∈ rows 4 ⊔ rows 8 := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ k
  · intro j
    simp only [sourceGenerators, Fin.addCases_left]
    exact (show rows 4 ≤ rows 4 ⊔ rows 8 from le_sup_left)
      (Subgroup.subset_closure (Set.mem_range_self j))
  · intro j
    simp only [sourceGenerators, Fin.addCases_right]
    exact (show rows 8 ≤ rows 4 ⊔ rows 8 from le_sup_right)
      (Subgroup.subset_closure (Set.mem_range_self j))

theorem element_mem_join : extensionElement ∈ rows 4 ⊔ rows 8 := by
  rw [← inclusion_equation]
  have hle : Subgroup.closure (Set.range sourceGenerators) ≤ rows 4 ⊔ rows 8 := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro g ⟨k, rfl⟩
    exact source_mem_join k
  exact hle (inclusionWord.eval_mem_closure sourceGenerators)

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 3) BinaryMenuCayley8T4.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 8 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T4.generators)) < _ at h
  rw [BinaryMenuCayley8T4.exact_card] at h
  exact h

theorem extended_le_join : extendedSeed ≤ rows 4 ⊔ rows 8 :=
  extension_le H _ ((seed_le 4).trans le_sup_left) extensionElement element_mem_join

end SymmetricSubgroupAsymptotics.S8Seed4LowJoin4_8Escape
end

end

section

/-! The join of the two actual low rows contains an ordinary-word
certified larger binary subgroup. No exact join order is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed5LowJoin1_2Escape
open S8Seed5LeftCosets S8Seed5LowModels FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![3, 4, 5, 0, 1, 2, 7, 6]
  invFun := ![3, 4, 5, 0, 1, 2, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators (k : Fin 6) : Ambient :=
  Fin.addCases (m := 3) (n := 3) (S8Seed5LowModels.generators 1) (S8Seed5LowModels.generators 2) k

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T5.generators BinaryMenuCayley8T5.generators where
  forward := {
    words := ![(.generator 0), (.inv (.generator 1))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.inv (.generator 1))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem normalizes_seed : extensionElement ∈ Subgroup.normalizer H := by
  apply Subgroup.mem_normalizer_iff_conj_image_eq.mpr
  exact congrArg (fun K : Subgroup Ambient => (K : Set Ambient))
    normalizerCertificate.map_closure_eq

theorem power_eq_one : extensionElement ^ (2 ^ 3) = 1 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)
  rw [BinaryMenuCayley8T5.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.generator 0) (.generator 3))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem source_mem_join (k : Fin 6) : sourceGenerators k ∈ rows 1 ⊔ rows 2 := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ k
  · intro j
    simp only [sourceGenerators, Fin.addCases_left]
    exact (show rows 1 ≤ rows 1 ⊔ rows 2 from le_sup_left)
      (Subgroup.subset_closure (Set.mem_range_self j))
  · intro j
    simp only [sourceGenerators, Fin.addCases_right]
    exact (show rows 2 ≤ rows 1 ⊔ rows 2 from le_sup_right)
      (Subgroup.subset_closure (Set.mem_range_self j))

theorem element_mem_join : extensionElement ∈ rows 1 ⊔ rows 2 := by
  rw [← inclusion_equation]
  have hle : Subgroup.closure (Set.range sourceGenerators) ≤ rows 1 ⊔ rows 2 := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro g ⟨k, rfl⟩
    exact source_mem_join k
  exact hle (inclusionWord.eval_mem_closure sourceGenerators)

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 3) BinaryMenuCayley8T5.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 8 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)) < _ at h
  rw [BinaryMenuCayley8T5.exact_card] at h
  exact h

theorem extended_le_join : extendedSeed ≤ rows 1 ⊔ rows 2 :=
  extension_le H _ ((seed_le 1).trans le_sup_left) extensionElement element_mem_join

end SymmetricSubgroupAsymptotics.S8Seed5LowJoin1_2Escape
end

end

section

/-! The join of the two actual low rows contains an ordinary-word
certified larger binary subgroup. No exact join order is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed5LowJoin1_3Escape
open S8Seed5LeftCosets S8Seed5LowModels FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![0, 7, 2, 3, 6, 5, 4, 1]
  invFun := ![0, 7, 2, 3, 6, 5, 4, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators (k : Fin 6) : Ambient :=
  Fin.addCases (m := 3) (n := 3) (S8Seed5LowModels.generators 1) (S8Seed5LowModels.generators 3) k

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T5.generators BinaryMenuCayley8T5.generators where
  forward := {
    words := ![(.inv (.generator 0)), (.inv (.generator 1))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.inv (.generator 0)), (.inv (.generator 1))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem normalizes_seed : extensionElement ∈ Subgroup.normalizer H := by
  apply Subgroup.mem_normalizer_iff_conj_image_eq.mpr
  exact congrArg (fun K : Subgroup Ambient => (K : Set Ambient))
    normalizerCertificate.map_closure_eq

theorem power_eq_one : extensionElement ^ (2 ^ 3) = 1 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)
  rw [BinaryMenuCayley8T5.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.generator 0) (.inv (.generator 3)))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem source_mem_join (k : Fin 6) : sourceGenerators k ∈ rows 1 ⊔ rows 3 := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ k
  · intro j
    simp only [sourceGenerators, Fin.addCases_left]
    exact (show rows 1 ≤ rows 1 ⊔ rows 3 from le_sup_left)
      (Subgroup.subset_closure (Set.mem_range_self j))
  · intro j
    simp only [sourceGenerators, Fin.addCases_right]
    exact (show rows 3 ≤ rows 1 ⊔ rows 3 from le_sup_right)
      (Subgroup.subset_closure (Set.mem_range_self j))

theorem element_mem_join : extensionElement ∈ rows 1 ⊔ rows 3 := by
  rw [← inclusion_equation]
  have hle : Subgroup.closure (Set.range sourceGenerators) ≤ rows 1 ⊔ rows 3 := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro g ⟨k, rfl⟩
    exact source_mem_join k
  exact hle (inclusionWord.eval_mem_closure sourceGenerators)

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 3) BinaryMenuCayley8T5.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 8 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)) < _ at h
  rw [BinaryMenuCayley8T5.exact_card] at h
  exact h

theorem extended_le_join : extendedSeed ≤ rows 1 ⊔ rows 3 :=
  extension_le H _ ((seed_le 1).trans le_sup_left) extensionElement element_mem_join

end SymmetricSubgroupAsymptotics.S8Seed5LowJoin1_3Escape
end

end

section

/-! The join of the two actual low rows contains an ordinary-word
certified larger binary subgroup. No exact join order is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed5LowJoin1_4Escape
open S8Seed5LeftCosets S8Seed5LowModels FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![1, 2, 7, 6, 3, 4, 5, 0]
  invFun := ![7, 0, 1, 4, 5, 6, 3, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators (k : Fin 6) : Ambient :=
  Fin.addCases (m := 3) (n := 3) (S8Seed5LowModels.generators 1) (S8Seed5LowModels.generators 4) k

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T5.generators BinaryMenuCayley8T5.generators where
  forward := {
    words := ![(.generator 0), (.generator 1)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem normalizes_seed : extensionElement ∈ Subgroup.normalizer H := by
  apply Subgroup.mem_normalizer_iff_conj_image_eq.mpr
  exact congrArg (fun K : Subgroup Ambient => (K : Set Ambient))
    normalizerCertificate.map_closure_eq

theorem power_eq_one : extensionElement ^ (2 ^ 3) = 1 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)
  rw [BinaryMenuCayley8T5.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.generator 0) (.inv (.generator 3)))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem source_mem_join (k : Fin 6) : sourceGenerators k ∈ rows 1 ⊔ rows 4 := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ k
  · intro j
    simp only [sourceGenerators, Fin.addCases_left]
    exact (show rows 1 ≤ rows 1 ⊔ rows 4 from le_sup_left)
      (Subgroup.subset_closure (Set.mem_range_self j))
  · intro j
    simp only [sourceGenerators, Fin.addCases_right]
    exact (show rows 4 ≤ rows 1 ⊔ rows 4 from le_sup_right)
      (Subgroup.subset_closure (Set.mem_range_self j))

theorem element_mem_join : extensionElement ∈ rows 1 ⊔ rows 4 := by
  rw [← inclusion_equation]
  have hle : Subgroup.closure (Set.range sourceGenerators) ≤ rows 1 ⊔ rows 4 := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro g ⟨k, rfl⟩
    exact source_mem_join k
  exact hle (inclusionWord.eval_mem_closure sourceGenerators)

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 3) BinaryMenuCayley8T5.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 8 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)) < _ at h
  rw [BinaryMenuCayley8T5.exact_card] at h
  exact h

theorem extended_le_join : extendedSeed ≤ rows 1 ⊔ rows 4 :=
  extension_le H _ ((seed_le 1).trans le_sup_left) extensionElement element_mem_join

end SymmetricSubgroupAsymptotics.S8Seed5LowJoin1_4Escape
end

end

section

/-! The join of the two actual low rows contains an ordinary-word
certified larger binary subgroup. No exact join order is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed5LowJoin3_4Escape
open S8Seed5LeftCosets S8Seed5LowModels FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![7, 2, 1, 4, 3, 6, 5, 0]
  invFun := ![7, 2, 1, 4, 3, 6, 5, 0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators (k : Fin 6) : Ambient :=
  Fin.addCases (m := 3) (n := 3) (S8Seed5LowModels.generators 3) (S8Seed5LowModels.generators 4) k

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T5.generators BinaryMenuCayley8T5.generators where
  forward := {
    words := ![(.inv (.generator 0)), (.inv (.generator 1))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.inv (.generator 0)), (.inv (.generator 1))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem normalizes_seed : extensionElement ∈ Subgroup.normalizer H := by
  apply Subgroup.mem_normalizer_iff_conj_image_eq.mpr
  exact congrArg (fun K : Subgroup Ambient => (K : Set Ambient))
    normalizerCertificate.map_closure_eq

theorem power_eq_one : extensionElement ^ (2 ^ 3) = 1 := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)
  rw [BinaryMenuCayley8T5.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.generator 0) (.inv (.generator 3)))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem source_mem_join (k : Fin 6) : sourceGenerators k ∈ rows 3 ⊔ rows 4 := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ k
  · intro j
    simp only [sourceGenerators, Fin.addCases_left]
    exact (show rows 3 ≤ rows 3 ⊔ rows 4 from le_sup_left)
      (Subgroup.subset_closure (Set.mem_range_self j))
  · intro j
    simp only [sourceGenerators, Fin.addCases_right]
    exact (show rows 4 ≤ rows 3 ⊔ rows 4 from le_sup_right)
      (Subgroup.subset_closure (Set.mem_range_self j))

theorem element_mem_join : extensionElement ∈ rows 3 ⊔ rows 4 := by
  rw [← inclusion_equation]
  have hle : Subgroup.closure (Set.range sourceGenerators) ≤ rows 3 ⊔ rows 4 := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro g ⟨k, rfl⟩
    exact source_mem_join k
  exact hle (inclusionWord.eval_mem_closure sourceGenerators)

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 3) BinaryMenuCayley8T5.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 8 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T5.generators)) < _ at h
  rw [BinaryMenuCayley8T5.exact_card] at h
  exact h

theorem extended_le_join : extendedSeed ≤ rows 3 ⊔ rows 4 :=
  extension_le H _ ((seed_le 3).trans le_sup_left) extensionElement element_mem_join

end SymmetricSubgroupAsymptotics.S8Seed5LowJoin3_4Escape
end

end
