import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed21To31NormalizerRoots
import SymmetricSubgroupAsymptotics.Binary.FiniteNormalizerPElementExtension
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteGeneratorEquivWordCertificate
import Mathlib.Tactic.FinCases
section

/-! One actual larger binary extension inside a selected adjunction.
Only ordinary words, a literal power equation, seed nonmembership and
normalizer equations are checked. No abstract row correspondence is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed22Root60BinaryExtension
open S8Seed22LeftCosets FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![3, 1, 2, 0, 7, 5, 6, 4]
  invFun := ![3, 1, 2, 0, 7, 5, 6, 4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed22NormalizerRoots.roots 60))
    BinaryMenuCayley8T22.generators

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T22.generators BinaryMenuCayley8T22.generators where
  forward := {
    words := ![(.generator 0), (.mul (.generator 0) (.mul (.generator 1) (.generator 2))), (.generator 2), (.mul (.generator 0) (.mul (.generator 3) (.generator 4))), (.generator 4)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.mul (.generator 0) (.mul (.generator 1) (.generator 2))), (.generator 2), (.mul (.generator 0) (.mul (.generator 3) (.generator 4))), (.generator 4)]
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

set_option maxHeartbeats 1000000 in
theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)
  rw [BinaryMenuCayley8T22.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.generator 0) (.mul (.generator 4) (.inv (.generator 0))))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_mem_adjoin : extensionElement ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 60)} : Subgroup Ambient) := by
  rw [← inclusion_equation]
  have h := inclusionWord.eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 5) BinaryMenuCayley8T22.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 32 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)) < _ at h
  rw [BinaryMenuCayley8T22.exact_card] at h
  exact h

theorem extended_le_adjoin : extendedSeed ≤
    H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 60)} :=
  extension_le H _ le_sup_left extensionElement element_mem_adjoin

end SymmetricSubgroupAsymptotics.S8Seed22Root60BinaryExtension
end

end

section

/-! One actual larger binary extension inside a selected adjunction.
Only ordinary words, a literal power equation, seed nonmembership and
normalizer equations are checked. No abstract row correspondence is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed22Root61BinaryExtension
open S8Seed22LeftCosets FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![3, 1, 2, 0, 7, 5, 6, 4]
  invFun := ![3, 1, 2, 0, 7, 5, 6, 4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed22NormalizerRoots.roots 61))
    BinaryMenuCayley8T22.generators

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T22.generators BinaryMenuCayley8T22.generators where
  forward := {
    words := ![(.generator 0), (.mul (.generator 0) (.mul (.generator 1) (.generator 2))), (.generator 2), (.mul (.generator 0) (.mul (.generator 3) (.generator 4))), (.generator 4)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.mul (.generator 0) (.mul (.generator 1) (.generator 2))), (.generator 2), (.mul (.generator 0) (.mul (.generator 3) (.generator 4))), (.generator 4)]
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

set_option maxHeartbeats 1000000 in
theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)
  rw [BinaryMenuCayley8T22.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.generator 0) (.mul (.generator 4) (.inv (.generator 0))))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_mem_adjoin : extensionElement ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 61)} : Subgroup Ambient) := by
  rw [← inclusion_equation]
  have h := inclusionWord.eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 5) BinaryMenuCayley8T22.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 32 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)) < _ at h
  rw [BinaryMenuCayley8T22.exact_card] at h
  exact h

theorem extended_le_adjoin : extendedSeed ≤
    H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 61)} :=
  extension_le H _ le_sup_left extensionElement element_mem_adjoin

end SymmetricSubgroupAsymptotics.S8Seed22Root61BinaryExtension
end

end

section

/-! One actual larger binary extension inside a selected adjunction.
Only ordinary words, a literal power equation, seed nonmembership and
normalizer equations are checked. No abstract row correspondence is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed22Root62BinaryExtension
open S8Seed22LeftCosets FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![2, 7, 0, 3, 4, 5, 6, 1]
  invFun := ![2, 7, 0, 3, 4, 5, 6, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed22NormalizerRoots.roots 62))
    BinaryMenuCayley8T22.generators

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T22.generators BinaryMenuCayley8T22.generators where
  forward := {
    words := ![(.generator 0), (.generator 1), (.mul (.generator 1) (.generator 2)), (.mul (.generator 0) (.generator 4)), (.mul (.generator 0) (.generator 3))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.mul (.generator 1) (.generator 2)), (.mul (.generator 0) (.generator 4)), (.mul (.generator 0) (.generator 3))]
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

set_option maxHeartbeats 1000000 in
theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)
  rw [BinaryMenuCayley8T22.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.generator 0) (.mul (.generator 5) (.inv (.generator 0))))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_mem_adjoin : extensionElement ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 62)} : Subgroup Ambient) := by
  rw [← inclusion_equation]
  have h := inclusionWord.eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 5) BinaryMenuCayley8T22.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 32 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)) < _ at h
  rw [BinaryMenuCayley8T22.exact_card] at h
  exact h

theorem extended_le_adjoin : extendedSeed ≤
    H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 62)} :=
  extension_le H _ le_sup_left extensionElement element_mem_adjoin

end SymmetricSubgroupAsymptotics.S8Seed22Root62BinaryExtension
end

end

section

/-! One actual larger binary extension inside a selected adjunction.
Only ordinary words, a literal power equation, seed nonmembership and
normalizer equations are checked. No abstract row correspondence is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed22Root63BinaryExtension
open S8Seed22LeftCosets FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![1, 0, 7, 4, 3, 6, 5, 2]
  invFun := ![1, 0, 7, 4, 3, 6, 5, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed22NormalizerRoots.roots 63))
    BinaryMenuCayley8T22.generators

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T22.generators BinaryMenuCayley8T22.generators where
  forward := {
    words := ![(.generator 0), (.generator 1), (.mul (.generator 1) (.generator 2)), (.mul (.generator 0) (.generator 4)), (.mul (.generator 0) (.generator 3))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.generator 1), (.mul (.generator 1) (.generator 2)), (.mul (.generator 0) (.generator 4)), (.mul (.generator 0) (.generator 3))]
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

set_option maxHeartbeats 1000000 in
theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)
  rw [BinaryMenuCayley8T22.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.generator 0) (.mul (.generator 3) (.inv (.generator 0))))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_mem_adjoin : extensionElement ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 63)} : Subgroup Ambient) := by
  rw [← inclusion_equation]
  have h := inclusionWord.eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 5) BinaryMenuCayley8T22.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 32 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)) < _ at h
  rw [BinaryMenuCayley8T22.exact_card] at h
  exact h

theorem extended_le_adjoin : extendedSeed ≤
    H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 63)} :=
  extension_le H _ le_sup_left extensionElement element_mem_adjoin

end SymmetricSubgroupAsymptotics.S8Seed22Root63BinaryExtension
end

end

section

/-! One actual larger binary extension inside a selected adjunction.
Only ordinary words, a literal power equation, seed nonmembership and
normalizer equations are checked. No abstract row correspondence is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed22Root64BinaryExtension
open S8Seed22LeftCosets FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![0, 5, 6, 3, 4, 1, 2, 7]
  invFun := ![0, 5, 6, 3, 4, 1, 2, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed22NormalizerRoots.roots 64))
    BinaryMenuCayley8T22.generators

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T22.generators BinaryMenuCayley8T22.generators where
  forward := {
    words := ![(.generator 0), (.mul (.generator 1) (.generator 2)), (.generator 2), (.mul (.generator 3) (.generator 4)), (.generator 4)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.mul (.generator 1) (.generator 2)), (.generator 2), (.mul (.generator 3) (.generator 4)), (.generator 4)]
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

set_option maxHeartbeats 1000000 in
theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)
  rw [BinaryMenuCayley8T22.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.generator 0) (.mul (.generator 4) (.inv (.generator 0))))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_mem_adjoin : extensionElement ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 64)} : Subgroup Ambient) := by
  rw [← inclusion_equation]
  have h := inclusionWord.eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 5) BinaryMenuCayley8T22.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 32 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)) < _ at h
  rw [BinaryMenuCayley8T22.exact_card] at h
  exact h

theorem extended_le_adjoin : extendedSeed ≤
    H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 64)} :=
  extension_le H _ le_sup_left extensionElement element_mem_adjoin

end SymmetricSubgroupAsymptotics.S8Seed22Root64BinaryExtension
end

end

section

/-! One actual larger binary extension inside a selected adjunction.
Only ordinary words, a literal power equation, seed nonmembership and
normalizer equations are checked. No abstract row correspondence is input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.S8Seed22Root65BinaryExtension
open S8Seed22LeftCosets FiniteNormalizerPElementExtension

def extensionElement : Ambient where
  toFun := ![7, 6, 5, 4, 3, 2, 1, 0]
  invFun := ![7, 6, 5, 4, 3, 2, 1, 0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed22NormalizerRoots.roots 65))
    BinaryMenuCayley8T22.generators

def normalizerCertificate : FiniteGeneratorEquivWordCertificate (MulAut.conj extensionElement)
    BinaryMenuCayley8T22.generators BinaryMenuCayley8T22.generators where
  forward := {
    words := ![(.generator 0), (.mul (.generator 1) (.generator 2)), (.generator 2), (.mul (.generator 3) (.generator 4)), (.generator 4)]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.generator 0), (.mul (.generator 1) (.generator 2)), (.generator 2), (.mul (.generator 3) (.generator 4)), (.generator 4)]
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

set_option maxHeartbeats 1000000 in
theorem outside_seed : extensionElement ∉ H := by
  change extensionElement ∉ Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)
  rw [BinaryMenuCayley8T22.certificate.mem_closure_iff]
  decide +kernel

def inclusionWord : FiniteGeneratorWord (Fin 6) := (.mul (.generator 0) (.mul (.generator 3) (.inv (.generator 0))))

theorem inclusion_equation : inclusionWord.eval sourceGenerators = extensionElement := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem element_mem_adjoin : extensionElement ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 65)} : Subgroup Ambient) := by
  rw [← inclusion_equation]
  have h := inclusionWord.eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

abbrev extendedSeed : Subgroup Ambient := H ⊔ Subgroup.zpowers extensionElement

theorem extended_isPGroup : IsPGroup 2 extendedSeed :=
  extension_isPGroup H (IsPGroup.of_card (n := 5) BinaryMenuCayley8T22.exact_card)
    extensionElement 3 power_eq_one normalizes_seed

theorem extended_card_gt : 32 < Nat.card extendedSeed := by
  have h := card_lt_extension H extensionElement outside_seed
  change Nat.card (Subgroup.closure (Set.range BinaryMenuCayley8T22.generators)) < _ at h
  rw [BinaryMenuCayley8T22.exact_card] at h
  exact h

theorem extended_le_adjoin : extendedSeed ≤
    H ⊔ Subgroup.closure {representatives (S8Seed22NormalizerRoots.roots 65)} :=
  extension_le H _ le_sup_left extensionElement element_mem_adjoin

end SymmetricSubgroupAsymptotics.S8Seed22Root65BinaryExtension
end

end
