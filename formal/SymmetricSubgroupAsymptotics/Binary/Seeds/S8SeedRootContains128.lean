import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed21To31NormalizerRoots
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteGeneratorWord
import Mathlib.Tactic.FinCases
section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root1Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 1))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.generator 2) (.mul (.generator 0) (.generator 2)))), (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 3) (.generator 2)))), (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 2) (.generator 1))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 1)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 1)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root1Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root2Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 2))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 1) (.generator 2)))), (.mul (.mul (.mul (.inv (.generator 0)) (.inv (.generator 1))) (.mul (.inv (.generator 0)) (.inv (.generator 0)))) (.mul (.mul (.inv (.generator 1)) (.inv (.generator 0))) (.mul (.generator 3) (.generator 1)))), (.mul (.mul (.mul (.generator 2) (.inv (.generator 0))) (.mul (.inv (.generator 1)) (.inv (.generator 0)))) (.mul (.mul (.inv (.generator 0)) (.inv (.generator 1))) (.mul (.inv (.generator 0)) (.generator 2))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 2)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 2)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root2Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root3Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 3))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 0) (.mul (.generator 0) (.generator 1))))), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.generator 3))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 3) (.mul (.generator 0) (.generator 0))))), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 0)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 3)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 3)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root3Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root4Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 4))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 1)) (.generator 3)))), (.mul (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.mul (.generator 3) (.inv (.generator 0))) (.mul (.generator 1) (.generator 0)))), (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 2))) (.mul (.mul (.inv (.generator 1)) (.generator 0)) (.mul (.inv (.generator 1)) (.inv (.generator 0)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 4)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 4)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root4Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root5Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 5))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 1))) (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))), (.mul (.mul (.inv (.generator 0)) (.mul (.inv (.generator 1)) (.inv (.generator 1)))) (.mul (.inv (.generator 0)) (.mul (.generator 3) (.generator 1)))), (.mul (.mul (.generator 2) (.mul (.inv (.generator 0)) (.inv (.generator 1)))) (.mul (.inv (.generator 1)) (.mul (.inv (.generator 0)) (.generator 2))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 5)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 5)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root5Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root6Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 6))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.generator 2) (.mul (.generator 0) (.generator 2)))), (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 0) (.generator 3))), (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 3) (.mul (.generator 0) (.generator 2))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 6)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 6)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root6Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root7Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 7))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.generator 3) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 3))) (.mul (.generator 0) (.mul (.generator 3) (.generator 0)))), (.mul (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 1)))) (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 7)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 7)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root7Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root8Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 8))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.inv (.generator 0)) (.mul (.generator 2) (.generator 1))) (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 0) (.generator 3))) (.mul (.mul (.inv (.generator 0)) (.inv (.generator 0))) (.mul (.inv (.generator 0)) (.generator 3)))), (.mul (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 3))) (.mul (.mul (.inv (.generator 0)) (.inv (.generator 1))) (.mul (.generator 2) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 8)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 8)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root8Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root9Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 9))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.inv (.generator 1))) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 2) (.inv (.generator 0))) (.mul (.generator 3) (.mul (.generator 1) (.generator 0))))), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 3) (.inv (.generator 1))) (.mul (.generator 3) (.inv (.generator 0))))), (.mul (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 0) (.generator 3))) (.mul (.mul (.generator 1) (.inv (.generator 0))) (.mul (.generator 2) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 9)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 9)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root9Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root10Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 10))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 0)))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.generator 0) (.mul (.inv (.generator 1)) (.inv (.generator 0)))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 1) (.inv (.generator 0))))), (.mul (.mul (.generator 2) (.mul (.inv (.generator 0)) (.inv (.generator 0)))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 2) (.inv (.generator 0)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 10)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 10)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root10Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root11Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 11))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 2))) (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 3)))), (.mul (.mul (.inv (.generator 1)) (.inv (.generator 0))) (.mul (.generator 2) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.generator 3) (.generator 1)) (.mul (.inv (.generator 0)) (.mul (.generator 2) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 11)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 11)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root11Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root12Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 12))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 1) (.mul (.generator 1) (.generator 1))) (.mul (.mul (.inv (.generator 0)) (.generator 3)) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 3))) (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 3)))), (.mul (.mul (.generator 3) (.mul (.inv (.generator 1)) (.inv (.generator 0)))) (.mul (.generator 3) (.mul (.generator 0) (.generator 3))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 12)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 12)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root12Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root13Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 13))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 0) (.generator 2))) (.mul (.mul (.generator 1) (.inv (.generator 0))) (.mul (.inv (.generator 1)) (.mul (.inv (.generator 0)) (.generator 3))))), (.mul (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 1) (.generator 3))) (.mul (.mul (.generator 2) (.inv (.generator 0))) (.mul (.generator 1) (.generator 0)))), (.mul (.mul (.mul (.generator 0) (.inv (.generator 1))) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.inv (.generator 1)) (.generator 2)) (.mul (.generator 0) (.generator 2))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 13)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 13)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root13Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root14Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 14))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 1))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.inv (.generator 0)) (.generator 1)))), (.mul (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.mul (.inv (.generator 1)) (.generator 0)) (.mul (.generator 3) (.generator 1)))), (.mul (.mul (.generator 2) (.mul (.generator 0) (.inv (.generator 1)))) (.mul (.mul (.generator 0) (.inv (.generator 1))) (.mul (.generator 0) (.generator 2))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 14)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 14)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root14Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root15Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 15))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 3) (.inv (.generator 1))) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.generator 0) (.mul (.generator 3) (.generator 1))) (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 3)))), (.mul (.mul (.inv (.generator 1)) (.mul (.generator 0) (.inv (.generator 1)))) (.mul (.generator 3) (.mul (.generator 0) (.inv (.generator 1)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 15)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 15)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root15Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root17Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 17))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 3) (.generator 2))) (.mul (.generator 3) (.mul (.inv (.generator 0)) (.generator 3)))), (.mul (.mul (.generator 0) (.mul (.inv (.generator 1)) (.inv (.generator 1)))) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 1)) (.generator 3)))), (.mul (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 0))) (.mul (.generator 1) (.mul (.generator 0) (.generator 3))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 17)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 17)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root17Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root18Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 18))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 3) (.mul (.inv (.generator 0)) (.generator 3))) (.mul (.generator 2) (.mul (.generator 3) (.generator 0)))), (.mul (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 1))) (.mul (.generator 1) (.mul (.generator 0) (.generator 3)))), (.mul (.mul (.inv (.generator 0)) (.mul (.inv (.generator 1)) (.inv (.generator 0)))) (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 3))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 18)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 18)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root18Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root19Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 19))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 1) (.mul (.generator 0) (.generator 0)))) (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 1))) (.mul (.generator 0) (.mul (.generator 0) (.generator 3))))), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 1) (.mul (.generator 0) (.generator 0)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 3) (.mul (.generator 0) (.generator 0)))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 3) (.mul (.inv (.generator 0)) (.inv (.generator 0))))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 19)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 19)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root19Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root20Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 20))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 2))) (.mul (.mul (.inv (.generator 1)) (.generator 0)) (.mul (.generator 2) (.generator 0)))), (.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 3))) (.mul (.generator 0) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.inv (.generator 0)) (.mul (.inv (.generator 0)) (.generator 3))) (.mul (.mul (.inv (.generator 0)) (.inv (.generator 0))) (.mul (.generator 3) (.generator 2))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 20)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 20)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root20Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root21Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 21))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 0)))) (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 0) (.generator 2)))), (.mul (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 0)))) (.mul (.mul (.generator 3) (.inv (.generator 1))) (.mul (.generator 0) (.generator 2))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 21)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 21)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root21Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T26. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed26Root22Contains128
open S8Seed26LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed26NormalizerRoots.roots 22))
    BinaryMenuCayley8T26.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.generator 0) (.mul (.generator 1) (.generator 2))), (.mul (.inv (.generator 0)) (.mul (.generator 3) (.generator 1))), (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 2)))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 22)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed26NormalizerRoots.roots 22)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed26Root22Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root1Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 1))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 2) (.generator 2)) (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 2)))))) (.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 2) (.generator 2)) (.mul (.generator 1) (.mul (.inv (.generator 2)) (.generator 0)))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 1)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 1)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root1Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root2Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 2))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 0) (.mul (.generator 0) (.generator 2)))) (.mul (.mul (.generator 2) (.mul (.generator 0) (.generator 0))) (.mul (.generator 0) (.mul (.generator 0) (.generator 2))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 2)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 2)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root2Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root3Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 3))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 2))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 0) (.generator 2)))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 3)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 3)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root3Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root4Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 4))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 2))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 1) (.mul (.generator 2) (.generator 0))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 4)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 4)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root4Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root5Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 5))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 0) (.mul (.generator 0) (.generator 2)))) (.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 2))) (.mul (.generator 2) (.mul (.generator 0) (.generator 0))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 5)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 5)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root5Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root6Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 6))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 1))) (.mul (.generator 2) (.mul (.generator 0) (.generator 2)))) (.mul (.mul (.generator 1) (.mul (.generator 2) (.generator 0))) (.mul (.generator 2) (.mul (.generator 1) (.inv (.generator 2)))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 6)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 6)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root6Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root7Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 7))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.mul (.generator 0) (.generator 2)))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 7)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 7)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root7Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root8Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 8))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 2) (.inv (.generator 0))) (.mul (.generator 2) (.generator 1))) (.mul (.mul (.generator 2) (.generator 2)) (.mul (.generator 1) (.mul (.inv (.generator 2)) (.generator 0))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 8)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 8)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root8Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root9Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 9))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 2)))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.mul (.generator 0) (.generator 2))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 9)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 9)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root9Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root10Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 10))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 2))) (.mul (.mul (.generator 2) (.generator 1)) (.mul (.inv (.generator 0)) (.inv (.generator 2))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 10)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 10)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root10Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root11Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 11))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 2)))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 11)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 11)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root11Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root12Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 12))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 0) (.inv (.generator 2))) (.mul (.generator 0) (.generator 0)))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 12)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 12)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root12Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root13Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 13))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 2) (.mul (.generator 0) (.generator 2)))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 13)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 13)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root13Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root14Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 14))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 0) (.mul (.generator 2) (.generator 2))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 14)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 14)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root14Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root15Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 15))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.inv (.generator 0)) (.generator 2))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 1) (.mul (.generator 0) (.generator 2))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 15)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 15)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root15Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root16Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 16))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 2))) (.mul (.generator 2) (.mul (.generator 1) (.generator 0)))) (.mul (.mul (.generator 1) (.mul (.generator 2) (.generator 2))) (.mul (.generator 1) (.mul (.generator 2) (.generator 2))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 16)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 16)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root16Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root17Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 17))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 2))) (.mul (.generator 0) (.mul (.generator 0) (.generator 2)))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 17)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 17)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root17Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root18Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 18))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 2))) (.mul (.mul (.generator 2) (.generator 1)) (.mul (.inv (.generator 0)) (.inv (.generator 2))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 18)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 18)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root18Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root19Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 19))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 2))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.inv (.generator 2)) (.generator 1)))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 19)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 19)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root19Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root20Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 20))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 0))) (.mul (.inv (.generator 2)) (.mul (.generator 1) (.generator 0)))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 20)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 20)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root20Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T27. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed27Root21Contains128
open S8Seed27LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 3 → Ambient :=
  Matrix.vecCons (representatives (S8Seed27NormalizerRoots.roots 21))
    BinaryMenuCayley8T27.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.inv (.generator 0)))) (.mul (.mul (.inv (.generator 0)) (.inv (.generator 2))) (.mul (.generator 0) (.mul (.generator 0) (.generator 2))))), (.generator 2)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 21)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed27NormalizerRoots.roots 21)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed27Root21Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root1Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 1))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 3) (.generator 0)) (.mul (.generator 1) (.generator 0))) (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 1) (.inv (.generator 3))))), (.generator 2), (.mul (.mul (.generator 3) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 1))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 1)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 1)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root1Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root2Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 2))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.generator 0))) (.mul (.mul (.generator 3) (.generator 0)) (.mul (.generator 0) (.generator 3)))), (.generator 2), (.mul (.mul (.mul (.generator 1) (.inv (.generator 0))) (.mul (.inv (.generator 3)) (.inv (.generator 0)))) (.mul (.mul (.inv (.generator 0)) (.inv (.generator 3))) (.mul (.inv (.generator 0)) (.generator 1))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 2)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 2)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root2Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root3Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 3))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 1) (.mul (.generator 2) (.inv (.generator 0)))) (.mul (.mul (.inv (.generator 3)) (.inv (.generator 3))) (.mul (.inv (.generator 0)) (.generator 3)))), (.generator 2), (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 2))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 0)) (.generator 1))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 3)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 3)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root3Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root4Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 4))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 1) (.generator 2))) (.mul (.mul (.generator 0) (.inv (.generator 3))) (.mul (.inv (.generator 0)) (.inv (.generator 3))))), (.generator 2), (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 1))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.inv (.generator 3)) (.inv (.generator 0)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 4)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 4)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root4Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root5Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 5))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 1) (.mul (.generator 3) (.generator 1))) (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 3) (.generator 0)))), (.generator 2), (.mul (.mul (.generator 1) (.mul (.inv (.generator 0)) (.inv (.generator 3)))) (.mul (.inv (.generator 3)) (.mul (.inv (.generator 0)) (.generator 1))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 5)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 5)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root5Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root6Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 6))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 3) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.inv (.generator 3))))), (.generator 2), (.mul (.mul (.generator 3) (.mul (.generator 0) (.generator 1))) (.mul (.generator 0) (.mul (.generator 1) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 6)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 6)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root6Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root7Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 7))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 3) (.mul (.generator 0) (.generator 2))) (.mul (.inv (.generator 3)) (.mul (.generator 0) (.generator 3)))), (.generator 2), (.mul (.mul (.inv (.generator 3)) (.generator 0)) (.mul (.generator 3) (.mul (.generator 2) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 7)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 7)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root7Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root8Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 8))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 2) (.mul (.generator 3) (.inv (.generator 0)))) (.mul (.mul (.generator 3) (.generator 1)) (.mul (.generator 3) (.generator 0)))), (.generator 2), (.mul (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 3))) (.mul (.generator 1) (.mul (.generator 3) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 8)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 8)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root8Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root9Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 9))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 3)) (.generator 1))) (.mul (.mul (.inv (.generator 0)) (.generator 3)) (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 3)))))), (.generator 2), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 3)) (.generator 1))) (.mul (.mul (.inv (.generator 0)) (.generator 3)) (.mul (.generator 0) (.generator 2))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 9)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 9)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root9Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root10Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 10))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.generator 2))) (.mul (.mul (.inv (.generator 3)) (.inv (.generator 0))) (.mul (.inv (.generator 3)) (.generator 2)))), (.generator 2), (.mul (.mul (.generator 2) (.mul (.generator 0) (.generator 2))) (.mul (.mul (.generator 3) (.generator 2)) (.mul (.inv (.generator 3)) (.inv (.generator 0)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 10)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 10)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root10Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root11Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 11))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 3)))) (.mul (.mul (.inv (.generator 3)) (.inv (.generator 0))) (.mul (.generator 2) (.inv (.generator 3))))), (.generator 2), (.mul (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 3)))) (.mul (.inv (.generator 3)) (.mul (.inv (.generator 0)) (.generator 2))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 11)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 11)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root11Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root12Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 12))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.inv (.generator 3)))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 3) (.generator 3)))), (.generator 2), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 1) (.generator 3))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 0) (.inv (.generator 3)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 12)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 12)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root12Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root13Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 13))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 3) (.mul (.generator 0) (.generator 2))) (.mul (.inv (.generator 3)) (.mul (.inv (.generator 0)) (.generator 3)))), (.generator 2), (.mul (.mul (.inv (.generator 3)) (.generator 0)) (.mul (.generator 3) (.mul (.generator 2) (.inv (.generator 0)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 13)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 13)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root13Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root14Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 14))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.inv (.generator 0)) (.inv (.generator 3))) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.inv (.generator 0)) (.inv (.generator 3))) (.mul (.generator 0) (.generator 3)))), (.generator 2), (.mul (.mul (.mul (.generator 3) (.generator 0)) (.mul (.generator 3) (.inv (.generator 0)))) (.mul (.mul (.inv (.generator 3)) (.inv (.generator 0))) (.mul (.generator 3) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 14)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 14)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root14Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root15Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 15))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 0)) (.generator 2))) (.mul (.mul (.generator 3) (.inv (.generator 0))) (.mul (.generator 2) (.mul (.generator 1) (.generator 2))))), (.generator 2), (.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.generator 0))) (.mul (.mul (.generator 3) (.generator 3)) (.mul (.generator 3) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 15)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 15)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root15Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root16Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 16))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 2) (.inv (.generator 0))) (.mul (.generator 2) (.inv (.generator 3))))), (.generator 2), (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 0)) (.generator 2))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 16)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 16)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root16Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root18Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 18))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 3) (.generator 3))) (.mul (.inv (.generator 0)) (.mul (.generator 3) (.generator 1)))), (.generator 2), (.mul (.mul (.inv (.generator 3)) (.mul (.generator 0) (.generator 3))) (.mul (.generator 3) (.mul (.inv (.generator 0)) (.inv (.generator 3)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 18)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 18)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root18Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root19Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 19))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 3))) (.mul (.generator 3) (.mul (.generator 0) (.generator 3)))), (.generator 2), (.mul (.mul (.inv (.generator 3)) (.mul (.inv (.generator 0)) (.generator 3))) (.mul (.generator 3) (.mul (.generator 0) (.inv (.generator 3)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 19)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 19)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root19Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root20Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 20))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 1) (.generator 2)) (.mul (.inv (.generator 0)) (.generator 3))), (.generator 2), (.mul (.mul (.generator 1) (.inv (.generator 0))) (.mul (.generator 2) (.generator 1)))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 20)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 20)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root20Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T28. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed28Root22Contains128
open S8Seed28LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed28NormalizerRoots.roots 22))
    BinaryMenuCayley8T28.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 0)))) (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 3)))), (.generator 2), (.mul (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 1))) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 22)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed28NormalizerRoots.roots 22)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed28Root22Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root1Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 1))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.generator 0) (.mul (.generator 5) (.generator 1))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 1)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 1)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root1Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root2Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 3, 1, 4, 2, 5, 7, 6]
  invFun := ![0, 2, 4, 1, 3, 5, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 2))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 4) (.generator 0))) (.mul (.generator 5) (.mul (.generator 0) (.generator 4)))), (.mul (.generator 5) (.mul (.generator 1) (.generator 4))), (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 3)))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 2)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 2)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root2Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root5Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 5))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 2) (.mul (.inv (.generator 0)) (.inv (.generator 0)))) (.mul (.generator 5) (.mul (.generator 4) (.generator 0)))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 5)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 5)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root5Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root6Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 6))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 5)) (.mul (.inv (.generator 0)) (.mul (.generator 5) (.generator 0)))) (.mul (.mul (.inv (.generator 4)) (.generator 0)) (.mul (.generator 5) (.mul (.generator 0) (.generator 4))))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 6)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 6)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root6Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root7Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 7))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 0))) (.mul (.generator 2) (.mul (.generator 0) (.generator 2)))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 7)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 7)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root7Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root8Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 8))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 4) (.generator 1))) (.mul (.mul (.inv (.generator 0)) (.generator 5)) (.mul (.generator 0) (.inv (.generator 4))))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 8)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 8)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root8Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root13Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 13))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 3) (.generator 5))) (.mul (.mul (.inv (.generator 0)) (.generator 5)) (.mul (.generator 1) (.generator 0)))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 13)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 13)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root13Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root14Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 14))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 1) (.inv (.generator 0)))) (.mul (.mul (.generator 4) (.generator 0)) (.mul (.generator 2) (.generator 0)))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 14)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 14)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root14Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root15Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 3, 1, 4, 2, 5, 7, 6]
  invFun := ![0, 2, 4, 1, 3, 5, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 15))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.generator 0) (.generator 5)), (.mul (.generator 5) (.mul (.generator 1) (.generator 4))), (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 5) (.generator 4)))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 15)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 15)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root15Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root20Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 20))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.mul (.generator 5) (.generator 0)))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 20)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 20)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root20Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root21Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 3, 1, 4, 2, 5, 7, 6]
  invFun := ![0, 2, 4, 1, 3, 5, 7, 6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 21))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.inv (.generator 4)) (.inv (.generator 0)))) (.mul (.generator 3) (.mul (.generator 0) (.generator 5)))), (.mul (.generator 5) (.mul (.generator 1) (.generator 4))), (.mul (.mul (.generator 0) (.generator 3)) (.mul (.inv (.generator 0)) (.inv (.generator 4))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 21)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 21)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root21Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root24Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 24))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.inv (.generator 4)))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 4) (.generator 0)))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 24)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 24)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root24Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root25Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 25))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 5) (.generator 4))) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 0)) (.generator 1)))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 25)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 25)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root25Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root26Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 26))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 1) (.mul (.generator 0) (.generator 1))) (.mul (.generator 0) (.mul (.generator 1) (.generator 0)))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 26)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 26)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root26Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root27Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 27))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 0) (.generator 4))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 5) (.generator 1)))), (.generator 5), (.mul (.generator 1) (.generator 5))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 27)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 27)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root27Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T29. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29Root31Contains128
open S8Seed29LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 3, 4, 2, 7, 5, 6]
  invFun := ![0, 1, 4, 2, 3, 6, 7, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 6 → Ambient :=
  Matrix.vecCons (representatives (S8Seed29NormalizerRoots.roots 31))
    BinaryMenuCayley8T29.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.inv (.generator 4)) (.generator 0))) (.mul (.inv (.generator 4)) (.mul (.generator 0) (.generator 4)))), (.mul (.mul (.generator 0) (.generator 4)) (.mul (.generator 5) (.inv (.generator 0)))), (.mul (.inv (.generator 0)) (.mul (.generator 4) (.inv (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 31)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed29NormalizerRoots.roots 31)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed29Root31Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root1Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 1))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.generator 0) (.inv (.generator 3))), (.mul (.generator 0) (.mul (.inv (.generator 3)) (.generator 2))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 1)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 1)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root1Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root2Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 2))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 3) (.generator 0)) (.mul (.generator 1) (.generator 0))) (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 1) (.inv (.generator 3))))), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 3)) (.mul (.generator 2) (.inv (.generator 3)))))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 2)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 2)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root2Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root3Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 3))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 1) (.mul (.inv (.generator 3)) (.inv (.generator 0))))) (.mul (.mul (.generator 1) (.mul (.generator 0) (.generator 3))) (.mul (.generator 0) (.mul (.inv (.generator 3)) (.generator 1))))), (.mul (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 3) (.mul (.generator 0) (.inv (.generator 3))))) (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 3) (.mul (.generator 1) (.generator 0))))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 3)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 3)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root3Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root4Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 4))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.inv (.generator 3)) (.generator 0))) (.mul (.inv (.generator 3)) (.mul (.generator 0) (.inv (.generator 3))))), (.mul (.mul (.generator 0) (.mul (.inv (.generator 3)) (.generator 0))) (.mul (.mul (.inv (.generator 3)) (.generator 0)) (.mul (.inv (.generator 3)) (.generator 2)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 4)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 4)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root4Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root5Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 5))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 1) (.generator 3)) (.mul (.inv (.generator 0)) (.generator 1))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 1) (.mul (.generator 0) (.inv (.generator 3)))))), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 1) (.generator 0))) (.mul (.mul (.generator 1) (.generator 0)) (.mul (.inv (.generator 3)) (.mul (.inv (.generator 0)) (.inv (.generator 0)))))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 5)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 5)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root5Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root6Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 6))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.inv (.generator 3)))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 3) (.generator 3)))), (.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 3))) (.mul (.mul (.generator 3) (.generator 0)) (.mul (.generator 0) (.generator 3)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 6)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 6)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root6Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root7Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 7))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 1) (.generator 2))) (.mul (.mul (.generator 0) (.inv (.generator 3))) (.mul (.inv (.generator 0)) (.inv (.generator 3))))), (.mul (.mul (.generator 1) (.mul (.generator 3) (.inv (.generator 0)))) (.mul (.mul (.generator 2) (.inv (.generator 0))) (.mul (.inv (.generator 3)) (.generator 0)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 7)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 7)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root7Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root8Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 8))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.inv (.generator 3)))) (.mul (.mul (.generator 0) (.inv (.generator 3))) (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 2))))), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.inv (.generator 3)))) (.mul (.mul (.generator 0) (.inv (.generator 3))) (.mul (.generator 1) (.inv (.generator 0))))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 8)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 8)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root8Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root9Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 9))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 3) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.inv (.generator 3))))), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 0) (.inv (.generator 3))) (.mul (.generator 2) (.inv (.generator 3))))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 9)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 9)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root9Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root10Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 10))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 2) (.generator 3)))), (.mul (.mul (.generator 0) (.mul (.generator 0) (.generator 3))) (.mul (.mul (.generator 0) (.generator 3)) (.mul (.inv (.generator 0)) (.generator 3)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 10)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 10)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root10Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root11Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 11))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 0)) (.generator 3)))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 0) (.mul (.inv (.generator 3)) (.generator 0))))), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 3)))) (.mul (.mul (.generator 0) (.generator 3)) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 0)) (.generator 3))))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 11)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 11)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root11Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root12Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 12))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 3)))) (.mul (.generator 0) (.mul (.generator 3) (.generator 3)))), (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 3) (.mul (.generator 0) (.generator 3)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 12)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 12)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root12Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root13Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 13))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 2) (.generator 3)) (.mul (.inv (.generator 0)) (.generator 1))) (.mul (.mul (.inv (.generator 3)) (.generator 1)) (.mul (.inv (.generator 3)) (.generator 0)))), (.mul (.mul (.generator 3) (.mul (.inv (.generator 0)) (.generator 1))) (.mul (.mul (.inv (.generator 3)) (.generator 1)) (.mul (.inv (.generator 3)) (.generator 0)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 13)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 13)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root13Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root14Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 14))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 0)) (.inv (.generator 3)))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.inv (.generator 3)) (.inv (.generator 0))))), (.mul (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 2) (.inv (.generator 3)))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 0) (.generator 3)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 14)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 14)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root14Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root15Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 15))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.generator 1))) (.mul (.mul (.generator 3) (.inv (.generator 0))) (.mul (.inv (.generator 3)) (.generator 2)))), (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 3))) (.mul (.mul (.generator 1) (.generator 3)) (.mul (.inv (.generator 0)) (.inv (.generator 3))))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 15)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 15)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root15Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root16Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 16))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.inv (.generator 3)) (.generator 1)) (.mul (.generator 0) (.generator 1)))), (.mul (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 0) (.generator 2))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 1) (.generator 0)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 16)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 16)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root16Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root17Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 17))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 3) (.generator 3))) (.mul (.inv (.generator 0)) (.mul (.generator 3) (.generator 2)))), (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 3) (.mul (.inv (.generator 0)) (.generator 3)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 17)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 17)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root17Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root18Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 18))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 0)))) (.mul (.generator 1) (.mul (.generator 2) (.generator 1)))), (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 1)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 18)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 18)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root18Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root19Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 19))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 3)) (.generator 1))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 1) (.inv (.generator 3))))), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.generator 2))) (.mul (.mul (.generator 1) (.generator 2)) (.mul (.generator 0) (.generator 1)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 19)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 19)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root19Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root20Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 20))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.inv (.generator 0)) (.mul (.generator 3) (.generator 3))) (.mul (.generator 0) (.mul (.generator 2) (.generator 3)))), (.mul (.mul (.generator 0) (.mul (.generator 1) (.generator 3))) (.mul (.mul (.generator 1) (.generator 3)) (.mul (.inv (.generator 0)) (.inv (.generator 3))))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 20)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 20)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root20Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T30. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed30Root21Contains128
open S8Seed30LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed30NormalizerRoots.roots 21))
    BinaryMenuCayley8T30.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.mul (.mul (.generator 0) (.mul (.generator 3) (.generator 3))) (.mul (.inv (.generator 0)) (.mul (.generator 2) (.generator 3)))), (.mul (.mul (.generator 0) (.mul (.generator 3) (.generator 3))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 3) (.generator 2)))), (.generator 3)]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 21)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed30NormalizerRoots.roots 21)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed30Root21Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root1Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 1))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.generator 2) (.mul (.generator 1) (.generator 0))), (.mul (.generator 1) (.generator 0))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 1)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 1)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root1Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root2Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 2, 1, 3, 4, 6, 5, 7]
  invFun := ![0, 2, 1, 3, 4, 6, 5, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 2))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 1))) (.mul (.generator 2) (.mul (.generator 0) (.generator 3)))) (.mul (.mul (.generator 1) (.mul (.generator 2) (.generator 0))) (.mul (.generator 3) (.mul (.generator 1) (.generator 2))))), (.mul (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 1) (.mul (.generator 2) (.generator 0)))) (.mul (.mul (.generator 3) (.mul (.generator 1) (.generator 2))) (.mul (.generator 0) (.mul (.generator 3) (.generator 1)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 2)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 2)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root2Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root3Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 3))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 0) (.mul (.generator 3) (.generator 1)))) (.mul (.mul (.generator 3) (.mul (.generator 0) (.generator 0))) (.mul (.generator 0) (.mul (.generator 1) (.generator 2))))), (.mul (.mul (.mul (.generator 1) (.inv (.generator 0))) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 0)) (.generator 3)))) (.mul (.mul (.generator 1) (.generator 3)) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 0)) (.inv (.generator 0))))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 3)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 3)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root3Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root4Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 4))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 0) (.mul (.generator 1) (.generator 3)))) (.mul (.mul (.generator 1) (.generator 2)) (.mul (.generator 0) (.mul (.generator 3) (.generator 0))))), (.mul (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 0) (.mul (.generator 1) (.generator 3)))) (.mul (.mul (.generator 1) (.generator 2)) (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 0))))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 4)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 4)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root4Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root5Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 5))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 3)) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 3) (.mul (.inv (.generator 0)) (.generator 3))))), (.mul (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 0) (.generator 3))) (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 0) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 5)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 5)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root5Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root6Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 2, 1, 3, 4, 6, 5, 7]
  invFun := ![0, 2, 1, 3, 4, 6, 5, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 6))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.generator 1))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.generator 1)))), (.mul (.mul (.generator 1) (.mul (.generator 0) (.generator 1))) (.mul (.mul (.generator 3) (.generator 1)) (.mul (.generator 0) (.generator 1))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 6)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 6)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root6Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root7Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 7))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 0)) (.inv (.generator 0)))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 0) (.mul (.generator 2) (.generator 1))))), (.mul (.mul (.mul (.inv (.generator 0)) (.inv (.generator 0))) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 0)) (.generator 1))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 7)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 7)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root7Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root8Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 8))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.mul (.generator 2) (.generator 1)))) (.mul (.mul (.generator 3) (.generator 1)) (.mul (.generator 0) (.mul (.generator 3) (.inv (.generator 0)))))), (.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.mul (.generator 2) (.generator 1)))) (.mul (.mul (.generator 3) (.generator 1)) (.mul (.generator 0) (.mul (.generator 2) (.generator 0)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 8)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 8)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root8Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root9Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 9))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 1) (.inv (.generator 0)))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 3) (.generator 0)))), (.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 1) (.inv (.generator 0)))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 2) (.inv (.generator 0)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 9)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 9)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root9Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root10Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 10))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 1))) (.mul (.generator 3) (.mul (.generator 1) (.generator 2)))) (.mul (.mul (.generator 0) (.mul (.generator 2) (.generator 1))) (.mul (.generator 3) (.mul (.generator 1) (.generator 2))))), (.mul (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 1) (.mul (.generator 2) (.generator 0)))) (.mul (.mul (.generator 2) (.mul (.generator 1) (.generator 3))) (.mul (.generator 1) (.mul (.generator 2) (.generator 0)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 10)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 10)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root10Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root11Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 11))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))) (.mul (.mul (.generator 1) (.mul (.generator 3) (.generator 1))) (.mul (.generator 2) (.mul (.generator 1) (.generator 3))))), (.mul (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 1) (.mul (.generator 2) (.generator 0)))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 1) (.mul (.generator 3) (.generator 1)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 11)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 11)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root11Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root12Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 2, 1, 3, 4, 6, 5, 7]
  invFun := ![0, 2, 1, 3, 4, 6, 5, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 12))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.generator 1))) (.mul (.mul (.generator 3) (.generator 1)) (.mul (.generator 2) (.mul (.generator 1) (.generator 3))))), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.generator 1))) (.mul (.mul (.generator 3) (.generator 1)) (.mul (.generator 2) (.generator 1))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 12)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 12)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root12Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root13Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 13))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.generator 0))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 3) (.mul (.generator 0) (.generator 1))))), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 2) (.generator 3))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 0) (.mul (.generator 0) (.generator 1)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 13)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 13)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root13Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root14Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 14))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.mul (.generator 0) (.generator 2)))) (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 2))))), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.inv (.generator 0)) (.generator 2))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.inv (.generator 0))))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 14)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 14)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root14Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root15Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 15))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 1) (.generator 2)) (.mul (.generator 0) (.generator 0))) (.mul (.mul (.generator 2) (.generator 0)) (.mul (.generator 1) (.mul (.generator 0) (.generator 3))))), (.mul (.mul (.mul (.generator 0) (.generator 0)) (.mul (.generator 2) (.generator 0))) (.mul (.mul (.generator 1) (.generator 0)) (.mul (.generator 3) (.generator 1))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 15)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 15)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root15Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root17Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 17))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 0) (.mul (.generator 3) (.inv (.generator 0))))) (.mul (.mul (.generator 1) (.generator 2)) (.mul (.generator 3) (.mul (.inv (.generator 0)) (.generator 2))))), (.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.generator 1))) (.mul (.mul (.generator 0) (.generator 3)) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.inv (.generator 0))))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 17)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 17)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root17Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root18Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 18))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 1) (.generator 3))) (.mul (.mul (.inv (.generator 0)) (.generator 1)) (.mul (.generator 2) (.mul (.generator 1) (.generator 0))))), (.mul (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 1) (.inv (.generator 0)))) (.mul (.mul (.generator 1) (.generator 2)) (.mul (.generator 1) (.mul (.generator 0) (.generator 2)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 18)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 18)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root18Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root19Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 19))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.mul (.generator 3) (.generator 1))) (.mul (.generator 2) (.mul (.generator 1) (.generator 3)))) (.mul (.mul (.inv (.generator 0)) (.mul (.generator 2) (.generator 1))) (.mul (.generator 3) (.mul (.generator 1) (.generator 2))))), (.mul (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 1) (.mul (.generator 2) (.generator 0)))) (.mul (.mul (.generator 3) (.mul (.generator 1) (.generator 2))) (.mul (.generator 1) (.mul (.generator 3) (.inv (.generator 0))))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 19)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 19)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root19Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root20Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 20))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.generator 1))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.mul (.generator 1) (.generator 3))))), (.mul (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.generator 1))) (.mul (.mul (.generator 0) (.generator 1)) (.mul (.generator 3) (.mul (.generator 1) (.generator 2)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 20)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 20)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root20Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root21Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 21))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.inv (.generator 0)))) (.mul (.mul (.generator 2) (.generator 1)) (.mul (.generator 3) (.mul (.generator 1) (.generator 2))))), (.mul (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 1) (.generator 2))) (.mul (.mul (.generator 0) (.generator 2)) (.mul (.generator 3) (.inv (.generator 0)))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 21)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 21)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root21Contains128
end

end

section

/-! One selected larger-seed inclusion for original8T31. Three ordinary
word equations exhibit an actual point-conjugate of original8T35 inside
the root adjunction. No order calculation is a theorem premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed31Root22Contains128
open S8Seed31LeftCosets

def conjugator : Ambient where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def sourceGenerators : Fin 4 → Ambient :=
  Matrix.vecCons (representatives (S8Seed31NormalizerRoots.roots 22))
    BinaryMenuCayley8T31.generators

def certificate : FiniteGeneratorWordCertificate
    (fun j => (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j))
    sourceGenerators where
  words := ![(.generator 1), (.mul (.mul (.mul (.generator 2) (.generator 1)) (.mul (.generator 3) (.generator 1))) (.mul (.mul (.generator 2) (.inv (.generator 0))) (.mul (.generator 2) (.mul (.generator 3) (.generator 0))))), (.mul (.mul (.mul (.generator 1) (.generator 3)) (.mul (.generator 1) (.generator 2))) (.mul (.mul (.inv (.generator 0)) (.generator 2)) (.mul (.generator 3) (.generator 0))))]
  equations := by
    intro j
    fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel

theorem contains_seed :
    MulAut.conj conjugator • Subgroup.closure (Set.range BinaryMenuCayley8T35.generators) ≤
      H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 22)} := by
  change (Subgroup.closure (Set.range BinaryMenuCayley8T35.generators)).map
    (MulAut.conj conjugator).toMonoidHom ≤ _
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j, rfl⟩
  change (MulAut.conj conjugator) (BinaryMenuCayley8T35.generators j) ∈
    (H ⊔ Subgroup.closure {representatives (S8Seed31NormalizerRoots.roots 22)} : Subgroup Ambient)
  rw [← certificate.equations j]
  have h := (certificate.words j).eval_mem_closure sourceGenerators
  simpa only [sourceGenerators, Matrix.range_cons, Subgroup.closure_union, sup_comm] using! h

end SymmetricSubgroupAsymptotics.S8Seed31Root22Contains128
end

end
