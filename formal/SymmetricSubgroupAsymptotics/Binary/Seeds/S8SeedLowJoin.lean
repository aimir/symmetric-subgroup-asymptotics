import SymmetricSubgroupAsymptotics.Binary.Seeds.S8SeedLowModels
import SymmetricSubgroupAsymptotics.Binary.FiniteSubgroupJoinWords
import SymmetricSubgroupAsymptotics.Binary.FiniteNormalizerPElementExtension
section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowJoin2_4
open S8Seed4LeftCosets S8Seed4LowModels

def sourceGenerators (k : Fin 6) : Ambient :=
  Fin.addCases (m := 3) (n := 3) (generators 2) (generators 4) k

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 1) where
  forward := {
    words := ![(.mul (.mul (.generator 1) (.mul (.generator 0) (.generator 1))) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.inv (.generator 1))))), (.generator 1), (.generator 2), (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.mul (.generator 1) (.generator 0)))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.generator 2))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem join_eq : rows 2 ⊔ rows 4 = rows 1 :=
  FiniteSubgroupAdjunctionCoverage.sup_eq_of_words (generators 2) (generators 4)
    (generators 1) certificate

end SymmetricSubgroupAsymptotics.S8Seed4LowJoin2_4
end

end

section

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4LowJoin4_6
open S8Seed4LeftCosets S8Seed4LowModels

def sourceGenerators (k : Fin 6) : Ambient :=
  Fin.addCases (m := 3) (n := 3) (generators 4) (generators 6) k

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (generators 3) where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)))), (.generator 1), (.generator 2), (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 1) (.generator 1)) (.mul (.generator 0) (.generator 2)))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.mul (.inv (.generator 1)) (.generator 0)))), (.generator 1), (.generator 2)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem join_eq : rows 4 ⊔ rows 6 = rows 3 :=
  FiniteSubgroupAdjunctionCoverage.sup_eq_of_words (generators 4) (generators 6)
    (generators 3) certificate

end SymmetricSubgroupAsymptotics.S8Seed4LowJoin4_6
end

end

section

/-! The join of the two actual low rows contains an ordinary-word
certified larger binary subgroup. No exact join order is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed9LowJoin1_2
open S8Seed9LeftCosets S8Seed9LowModels FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![0, 1, 2, 6, 5, 4, 3, 7]
  invFun := ![0, 1, 2, 6, 5, 4, 3, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators (k : Fin 10) : Ambient :=
  Fin.addCases (m := 5) (n := 5) (S8Seed9LowModels.generators 1) (S8Seed9LowModels.generators 2) k

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T9.generators BinaryMenuCayley8T9.generators where
  forward := {
    words := ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.generator 2))), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.mul (.generator 0) (.mul (.generator 1) (.generator 2))), (.generator 3)]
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
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)
  rw [BinaryMenuCayley8T9.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 10) := (.mul (.mul (.generator 0) (.generator 4)) (.mul (.generator 5) (.mul (.generator 4) (.generator 0))))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem source_mem_join (k : Fin 10) : sourceGenerators k ∈ rows 1 ⊔ rows 2 := by
  refine Fin.addCases (m := 5) (n := 5) ?_ ?_ k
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
  extension_isPGroup H (IsPGroup.of_card (n := 4) BinaryMenuCayley8T9.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 16 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)) < _ at h
  rw [BinaryMenuCayley8T9.exact_card] at h
  exact h

theorem extended_le_join : extendedSeed ≤ rows 1 ⊔ rows 2 :=
  extension_le H _ ((seed_le 1).trans le_sup_left) extensionElement element_mem_join

end SymmetricSubgroupAsymptotics.S8Seed9LowJoin1_2
end

end

section

/-! The join of the two actual low rows contains an ordinary-word
certified larger binary subgroup. No exact join order is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed9LowJoin1_3
open S8Seed9LeftCosets S8Seed9LowModels FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![7, 1, 2, 4, 3, 5, 6, 0]
  invFun := ![7, 1, 2, 4, 3, 5, 6, 0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators (k : Fin 10) : Ambient :=
  Fin.addCases (m := 5) (n := 5) (S8Seed9LowModels.generators 1) (S8Seed9LowModels.generators 3) k

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T9.generators BinaryMenuCayley8T9.generators where
  forward := {
    words := ![(.generator 0), (.mul (.generator 0) (.generator 1)), (.generator 2), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.mul (.generator 0) (.generator 1)), (.generator 2), (.generator 3)]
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
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)
  rw [BinaryMenuCayley8T9.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 10) := (.mul (.mul (.generator 0) (.generator 4)) (.mul (.generator 5) (.mul (.generator 4) (.generator 0))))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem source_mem_join (k : Fin 10) : sourceGenerators k ∈ rows 1 ⊔ rows 3 := by
  refine Fin.addCases (m := 5) (n := 5) ?_ ?_ k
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
  extension_isPGroup H (IsPGroup.of_card (n := 4) BinaryMenuCayley8T9.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 16 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)) < _ at h
  rw [BinaryMenuCayley8T9.exact_card] at h
  exact h

theorem extended_le_join : extendedSeed ≤ rows 1 ⊔ rows 3 :=
  extension_le H _ ((seed_le 1).trans le_sup_left) extensionElement element_mem_join

end SymmetricSubgroupAsymptotics.S8Seed9LowJoin1_3
end

end

section

/-! The join of the two actual low rows contains an ordinary-word
certified larger binary subgroup. No exact join order is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed9LowJoin1_4
open S8Seed9LeftCosets S8Seed9LowModels FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![7, 1, 2, 3, 4, 6, 5, 0]
  invFun := ![7, 1, 2, 3, 4, 6, 5, 0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators (k : Fin 10) : Ambient :=
  Fin.addCases (m := 5) (n := 5) (S8Seed9LowModels.generators 1) (S8Seed9LowModels.generators 4) k

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T9.generators BinaryMenuCayley8T9.generators where
  forward := {
    words := ![(.generator 0), (.mul (.generator 0) (.generator 1)), (.mul (.generator 0) (.generator 2)), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.mul (.generator 0) (.generator 1)), (.mul (.generator 0) (.generator 2)), (.generator 3)]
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
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)
  rw [BinaryMenuCayley8T9.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 10) := (.mul (.mul (.generator 0) (.mul (.generator 4) (.generator 5))) (.mul (.mul (.generator 0) (.generator 5)) (.mul (.generator 4) (.generator 0))))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem source_mem_join (k : Fin 10) : sourceGenerators k ∈ rows 1 ⊔ rows 4 := by
  refine Fin.addCases (m := 5) (n := 5) ?_ ?_ k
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
  extension_isPGroup H (IsPGroup.of_card (n := 4) BinaryMenuCayley8T9.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 16 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)) < _ at h
  rw [BinaryMenuCayley8T9.exact_card] at h
  exact h

theorem extended_le_join : extendedSeed ≤ rows 1 ⊔ rows 4 :=
  extension_le H _ ((seed_le 1).trans le_sup_left) extensionElement element_mem_join

end SymmetricSubgroupAsymptotics.S8Seed9LowJoin1_4
end

end

section

/-! The join of the two actual low rows contains an ordinary-word
certified larger binary subgroup. No exact join order is an input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed9LowJoin2_4
open S8Seed9LeftCosets S8Seed9LowModels FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![7, 1, 2, 3, 4, 6, 5, 0]
  invFun := ![7, 1, 2, 3, 4, 6, 5, 0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators (k : Fin 10) : Ambient :=
  Fin.addCases (m := 5) (n := 5) (S8Seed9LowModels.generators 2) (S8Seed9LowModels.generators 4) k

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T9.generators BinaryMenuCayley8T9.generators where
  forward := {
    words := ![(.generator 0), (.mul (.generator 0) (.generator 1)), (.mul (.generator 0) (.generator 2)), (.generator 3)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.mul (.generator 0) (.generator 1)), (.mul (.generator 0) (.generator 2)), (.generator 3)]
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
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)
  rw [BinaryMenuCayley8T9.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 10) := (.mul (.generator 0) (.mul (.generator 5) (.generator 0)))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem source_mem_join (k : Fin 10) : sourceGenerators k ∈ rows 2 ⊔ rows 4 := by
  refine Fin.addCases (m := 5) (n := 5) ?_ ?_ k
  · intro j
    simp only [sourceGenerators, Fin.addCases_left]
    exact (show rows 2 ≤ rows 2 ⊔ rows 4 from le_sup_left)
      (Subgroup.subset_closure (Set.mem_range_self j))
  · intro j
    simp only [sourceGenerators, Fin.addCases_right]
    exact (show rows 4 ≤ rows 2 ⊔ rows 4 from le_sup_right)
      (Subgroup.subset_closure (Set.mem_range_self j))

theorem element_mem_join : extensionElement ∈ rows 2 ⊔ rows 4 := by
  rw [← inclusion_equation]
  have hle : Subgroup.closure (Set.range sourceGenerators) ≤ rows 2 ⊔ rows 4 := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro g ⟨k, rfl⟩
    exact source_mem_join k
  exact hle (inclusionWord.eval_mem_closure sourceGenerators)

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 4) BinaryMenuCayley8T9.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 16 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T9.generators)) < _ at h
  rw [BinaryMenuCayley8T9.exact_card] at h
  exact h

theorem extended_le_join : extendedSeed ≤ rows 2 ⊔ rows 4 :=
  extension_le H _ ((seed_le 2).trans le_sup_left) extensionElement element_mem_join

end SymmetricSubgroupAsymptotics.S8Seed9LowJoin2_4
end

end

section

/-! One ordinary-word join certificate for the actual low-row diamond. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed18LowJoin2_3
open S8Seed18LeftCosets

def sourceGenerators (k : Fin 12) : Ambient :=
  Fin.addCases (m := 6) (n := 6) (S8Seed18LowModels.generators 2)
    (S8Seed18LowModels.generators 3) k

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (S8Seed18LowModels.generators 1) where
  forward := {
    words := ![(.mul (.mul (.generator 4) (.inv (.generator 0))) (.mul (.generator 3) (.generator 0))), (.generator 1), (.generator 2), (.generator 3), (.generator 4), (.generator 5), (.mul (.mul (.generator 0) (.generator 4)) (.mul (.generator 3) (.generator 0))), (.generator 1), (.generator 2), (.generator 3), (.generator 4), (.generator 5)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.generator 0) (.inv (.generator 6))), (.generator 1), (.generator 2), (.generator 3), (.generator 4), (.generator 5)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : S8Seed18LowModels.rows 2 ⊔ S8Seed18LowModels.rows 3 =
    S8Seed18LowModels.rows 1 :=
  FiniteSubgroupAdjunctionCoverage.sup_eq_of_words _ _ _ certificate

end SymmetricSubgroupAsymptotics.S8Seed18LowJoin2_3
end

end

section

/-! One exact low join above original8T29:models1 and4 give model2.
Both inclusions follow from ordinary words in actual permutations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed29LowJoin1_4
open S8Seed29LeftCosets

def sourceGenerators (k : Fin 12) : Ambient :=
  Fin.addCases (m := 6) (n := 6) (S8Seed29LowModels.generators 1)
    (S8Seed29LowModels.generators 4) k

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (S8Seed29LowModels.generators 2) where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.generator 5)) (.mul (.generator 0) (.mul (.generator 2) (.generator 5)))), (.generator 1), (.generator 2), (.generator 3), (.generator 4), (.generator 5), (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 3))) (.mul (.generator 5) (.mul (.inv (.generator 0)) (.generator 5)))), (.generator 1), (.generator 2), (.generator 3), (.generator 4), (.generator 5)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 4) (.mul (.generator 0) (.generator 6))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 6) (.generator 2)))), (.generator 1), (.generator 2), (.generator 3), (.generator 4), (.generator 5)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : S8Seed29LowModels.rows 1 ⊔ S8Seed29LowModels.rows 4 =
    S8Seed29LowModels.rows 2 :=
  FiniteSubgroupAdjunctionCoverage.sup_eq_of_words _ _ _ certificate

end SymmetricSubgroupAsymptotics.S8Seed29LowJoin1_4
end

end

section

/-! One exact low join above original8T29:models4 and7 give model3.
Both inclusions follow from ordinary words in actual permutations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed29LowJoin4_7
open S8Seed29LeftCosets

def sourceGenerators (k : Fin 12) : Ambient :=
  Fin.addCases (m := 6) (n := 6) (S8Seed29LowModels.generators 4)
    (S8Seed29LowModels.generators 7) k

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (S8Seed29LowModels.generators 3) where
  forward := {
    words := ![(.mul (.mul (.generator 5) (.generator 0)) (.mul (.generator 3) (.inv (.generator 0)))), (.generator 1), (.generator 2), (.generator 3), (.generator 4), (.generator 5), (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.mul (.generator 0) (.generator 1)))), (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 0)))), (.generator 2), (.mul (.generator 2) (.mul (.generator 3) (.generator 5))), (.generator 4), (.generator 5)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 6) (.generator 4))), (.generator 1), (.generator 2), (.generator 3), (.generator 4), (.generator 5)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : S8Seed29LowModels.rows 4 ⊔ S8Seed29LowModels.rows 7 =
    S8Seed29LowModels.rows 3 :=
  FiniteSubgroupAdjunctionCoverage.sup_eq_of_words _ _ _ certificate

end SymmetricSubgroupAsymptotics.S8Seed29LowJoin4_7
end

end

section

/-! One exact low join above original8T29:models5 and7 give model1.
Both inclusions follow from ordinary words in actual permutations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed29LowJoin5_7
open S8Seed29LeftCosets

def sourceGenerators (k : Fin 12) : Ambient :=
  Fin.addCases (m := 6) (n := 6) (S8Seed29LowModels.generators 5)
    (S8Seed29LowModels.generators 7) k

def certificate : FiniteGeneratorEquivWordCertificate (MulEquiv.refl Ambient)
    sourceGenerators (S8Seed29LowModels.generators 1) where
  forward := {
    words := ![(.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 5) (.mul (.generator 0) (.generator 5)))), (.generator 1), (.generator 2), (.generator 3), (.generator 4), (.generator 5), (.mul (.mul (.generator 0) (.mul (.inv (.generator 4)) (.generator 0))) (.mul (.generator 4) (.mul (.inv (.generator 0)) (.inv (.generator 4))))), (.mul (.generator 4) (.mul (.generator 1) (.generator 4))), (.generator 2), (.mul (.generator 2) (.mul (.generator 3) (.generator 5))), (.generator 4), (.generator 5)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.mul (.generator 6) (.generator 4)) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 4)) (.inv (.generator 6))))), (.generator 1), (.generator 2), (.generator 3), (.generator 4), (.generator 5)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem exact_eq : S8Seed29LowModels.rows 5 ⊔ S8Seed29LowModels.rows 7 =
    S8Seed29LowModels.rows 1 :=
  FiniteSubgroupAdjunctionCoverage.sup_eq_of_words _ _ _ certificate

end SymmetricSubgroupAsymptotics.S8Seed29LowJoin5_7
end

end
