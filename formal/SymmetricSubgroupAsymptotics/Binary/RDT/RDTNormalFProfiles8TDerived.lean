import SymmetricSubgroupAsymptotics.Certificates.RDTNormal8T28.Registry
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedGeneratorWords
import SymmetricSubgroupAsymptotics.GroupTheory.FiniteQuotientInvariantCertificates
import SymmetricSubgroupAsymptotics.Certificates.RDTNormal8T29.Registry
import SymmetricSubgroupAsymptotics.Certificates.Normal8.Registry8T
import SymmetricSubgroupAsymptotics.Certificates.RDTNormal8T31.Registry
section

/-! Literal membership masks and the actual derived subgroup of 8T28.
Selected by export_lean_carrier_profiles_selected.py. Stored carrier profiles
are not proof inputs; every mask is bound to the same original elements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped commutatorElement
namespace SymmetricSubgroupAsymptotics.RDTBinaryNormal8T28
local instance derivedMasksSourceGroup : Group Source := BinaryMenuCayley8T28.group

def derivedIndex : Fin 13 := 3

def sourceIndexEquiv : Fin 64 ≃ Source where
  toFun i := ⟨i⟩
  invFun x := x.index
  left_inv _ := rfl
  right_inv _ := rfl

/-- Membership in the same accepted 13 literal normal subgroups. -/
def normalMask (i : Fin 13) (x : Fin 64) : Bool :=
  ((if i.val < 6 then (if i.val < 3 then (if i.val < 1 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] else (if i.val < 2 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] else #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true])) else (if i.val < 4 then #[false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true] else (if i.val < 5 then #[false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true] else #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true]))) else (if i.val < 9 then (if i.val < 7 then #[false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true] else (if i.val < 8 then #[false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true] else #[false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,true])) else (if i.val < 11 then (if i.val < 10 then #[true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true] else #[false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true]) else (if i.val < 12 then #[false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] else #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true])))) : Array Bool)[x.val]!

private theorem normalMask_checked0 : ∀ x : Fin 64,
    normalMask 0 x = true ↔ ∃ j : Fin 1,
      N0.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked1 : ∀ x : Fin 64,
    normalMask 1 x = true ↔ ∃ j : Fin 2,
      N1.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked2 : ∀ x : Fin 64,
    normalMask 2 x = true ↔ ∃ j : Fin 4,
      N2.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked3 : ∀ x : Fin 64,
    normalMask 3 x = true ↔ ∃ j : Fin 8,
      N3.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked4 : ∀ x : Fin 64,
    normalMask 4 x = true ↔ ∃ j : Fin 8,
      N4.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked5 : ∀ x : Fin 64,
    normalMask 5 x = true ↔ ∃ j : Fin 8,
      N5.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked6 : ∀ x : Fin 64,
    normalMask 6 x = true ↔ ∃ j : Fin 16,
      N6.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked7 : ∀ x : Fin 64,
    normalMask 7 x = true ↔ ∃ j : Fin 16,
      N7.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked8 : ∀ x : Fin 64,
    normalMask 8 x = true ↔ ∃ j : Fin 16,
      N8.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked9 : ∀ x : Fin 64,
    normalMask 9 x = true ↔ ∃ j : Fin 32,
      N9.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked10 : ∀ x : Fin 64,
    normalMask 10 x = true ↔ ∃ j : Fin 32,
      N10.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked11 : ∀ x : Fin 64,
    normalMask 11 x = true ↔ ∃ j : Fin 32,
      N11.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked12 : ∀ x : Fin 64,
    normalMask 12 x = true ↔ ∃ j : Fin 64,
      N12.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

theorem normalMask_mem (i : Fin 13) (x : Source) :
    normalMask i x.index = true ↔ x ∈ (states i).kernel := by
  fin_cases i
  · exact (normalMask_checked0 x.index).trans
      (N0.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked1 x.index).trans
      (N1.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked2 x.index).trans
      (N2.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked3 x.index).trans
      (N3.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked4 x.index).trans
      (N4.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked5 x.index).trans
      (N5.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked6 x.index).trans
      (N6.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked7 x.index).trans
      (N7.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked8 x.index).trans
      (N8.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked9 x.index).trans
      (N9.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked10 x.index).trans
      (N10.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked11 x.index).trans
      (N11.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked12 x.index).trans
      (N12.normalCertificate.mem_closure_iff x).symm

private def derivedWord0 : DerivedGeneratorWord (Fin 3) := .one
private def derivedWord1 : DerivedGeneratorWord (Fin 3) := .comm 0 1
private def derivedWord2 : DerivedGeneratorWord (Fin 3) := .comm 0 2
private def derivedWord3 : DerivedGeneratorWord (Fin 3) := .comm 1 2
private def derivedWord4 : DerivedGeneratorWord (Fin 3) := .mul derivedWord1 derivedWord2
private def derivedWord5 : DerivedGeneratorWord (Fin 3) := .mul derivedWord1 derivedWord3
private def derivedWord6 : DerivedGeneratorWord (Fin 3) := .mul derivedWord2 derivedWord3
private def derivedWord7 : DerivedGeneratorWord (Fin 3) := .conj 0 derivedWord3

private def derivedWords (j : Fin 3) : DerivedGeneratorWord (Fin 3) :=
  (if j.val < 1 then derivedWord4 else (if j.val < 2 then derivedWord2 else derivedWord7))

private theorem derivedWords_checked : ∀ j : Fin 3,
    (derivedWords j).eval generators = N3.normalGenerators j := by
  intro j
  fin_cases j <;> decide +kernel

private def generatorCommutatorRow (i j : Fin 3) : Fin 8 :=
  ((if i.val < 1 then #[7,6,3] else (if i.val < 2 then #[6,7,5] else #[3,5,7])) : Array (Fin 8))[j.val]!

private theorem generatorCommutators_checked : ∀ i j : Fin 3,
    ⁅generators i, generators j⁆ =
      (⟨N3.normalCertificate.rows (generatorCommutatorRow i j)⟩ : Source) := by
  decide +kernel

/-- N3 is identified with the actual derived subgroup in both directions. -/
theorem source_derived_eq : commutator Source = N3.kernel := by
  apply le_antisymm
  · apply commutator_le_of_generator_commutators N3.kernel generators generators_full
    intro i j
    rw [generatorCommutators_checked]
    exact binaryNormalRow_mem N3.normalCertificate _
  · change Subgroup.closure (Set.range N3.normalGenerators) ≤ commutator Source
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, rfl⟩
    rw [← derivedWords_checked j]
    exact (derivedWords j).eval_mem_commutator generators

theorem source_derived_state_eq : commutator Source = (states derivedIndex).kernel :=
  source_derived_eq

theorem source_derived_card : Nat.card (commutator Source) = 8 := by
  rw [source_derived_eq]
  exact N3.kernel_card

end SymmetricSubgroupAsymptotics.RDTBinaryNormal8T28

end

end

section

/-! Literal membership masks and the actual derived subgroup of 8T29.
Selected by export_lean_carrier_profiles_selected.py. Stored carrier profiles
are not proof inputs; every mask is bound to the same original elements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped commutatorElement
namespace SymmetricSubgroupAsymptotics.RDTBinaryNormal8T29
local instance derivedMasksSourceGroup : Group Source := BinaryMenuCayley8T29.group

def derivedIndex : Fin 27 := 5

def sourceIndexEquiv : Fin 64 ≃ Source where
  toFun i := ⟨i⟩
  invFun x := x.index
  left_inv _ := rfl
  right_inv _ := rfl

/-- Membership in the same accepted 27 literal normal subgroups. -/
def normalMask (i : Fin 27) (x : Fin 64) : Bool :=
  ((if i.val < 13 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] else (if i.val < 2 then #[false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] else #[true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true])) else (if i.val < 4 then #[false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] else (if i.val < 5 then #[false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true] else #[true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true]))) else (if i.val < 9 then (if i.val < 7 then #[true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true] else (if i.val < 8 then #[true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true] else #[false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true])) else (if i.val < 11 then (if i.val < 10 then #[false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,true] else #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true]) else (if i.val < 12 then #[false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true] else #[true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true])))) else (if i.val < 20 then (if i.val < 16 then (if i.val < 14 then #[true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,false,true] else (if i.val < 15 then #[true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true] else #[true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,false,true])) else (if i.val < 18 then (if i.val < 17 then #[true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,true] else #[true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true]) else (if i.val < 19 then #[true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,true] else #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true]))) else (if i.val < 23 then (if i.val < 21 then #[true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true] else (if i.val < 22 then #[true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true] else #[true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true])) else (if i.val < 25 then (if i.val < 24 then #[true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,true,false,true,false,false,true,false,true] else #[true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true]) else (if i.val < 26 then #[true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true] else #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]))))) : Array Bool)[x.val]!

private theorem normalMask_checked0 : ∀ x : Fin 64,
    normalMask 0 x = true ↔ ∃ j : Fin 1,
      N0.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked1 : ∀ x : Fin 64,
    normalMask 1 x = true ↔ ∃ j : Fin 2,
      N1.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked2 : ∀ x : Fin 64,
    normalMask 2 x = true ↔ ∃ j : Fin 4,
      N2.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked3 : ∀ x : Fin 64,
    normalMask 3 x = true ↔ ∃ j : Fin 4,
      N3.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked4 : ∀ x : Fin 64,
    normalMask 4 x = true ↔ ∃ j : Fin 4,
      N4.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked5 : ∀ x : Fin 64,
    normalMask 5 x = true ↔ ∃ j : Fin 8,
      N5.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked6 : ∀ x : Fin 64,
    normalMask 6 x = true ↔ ∃ j : Fin 8,
      N6.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked7 : ∀ x : Fin 64,
    normalMask 7 x = true ↔ ∃ j : Fin 8,
      N7.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked8 : ∀ x : Fin 64,
    normalMask 8 x = true ↔ ∃ j : Fin 8,
      N8.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked9 : ∀ x : Fin 64,
    normalMask 9 x = true ↔ ∃ j : Fin 8,
      N9.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked10 : ∀ x : Fin 64,
    normalMask 10 x = true ↔ ∃ j : Fin 8,
      N10.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked11 : ∀ x : Fin 64,
    normalMask 11 x = true ↔ ∃ j : Fin 8,
      N11.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked12 : ∀ x : Fin 64,
    normalMask 12 x = true ↔ ∃ j : Fin 16,
      N12.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked13 : ∀ x : Fin 64,
    normalMask 13 x = true ↔ ∃ j : Fin 16,
      N13.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked14 : ∀ x : Fin 64,
    normalMask 14 x = true ↔ ∃ j : Fin 16,
      N14.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked15 : ∀ x : Fin 64,
    normalMask 15 x = true ↔ ∃ j : Fin 16,
      N15.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked16 : ∀ x : Fin 64,
    normalMask 16 x = true ↔ ∃ j : Fin 16,
      N16.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked17 : ∀ x : Fin 64,
    normalMask 17 x = true ↔ ∃ j : Fin 16,
      N17.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked18 : ∀ x : Fin 64,
    normalMask 18 x = true ↔ ∃ j : Fin 16,
      N18.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked19 : ∀ x : Fin 64,
    normalMask 19 x = true ↔ ∃ j : Fin 32,
      N19.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked20 : ∀ x : Fin 64,
    normalMask 20 x = true ↔ ∃ j : Fin 32,
      N20.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked21 : ∀ x : Fin 64,
    normalMask 21 x = true ↔ ∃ j : Fin 32,
      N21.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked22 : ∀ x : Fin 64,
    normalMask 22 x = true ↔ ∃ j : Fin 32,
      N22.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked23 : ∀ x : Fin 64,
    normalMask 23 x = true ↔ ∃ j : Fin 32,
      N23.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked24 : ∀ x : Fin 64,
    normalMask 24 x = true ↔ ∃ j : Fin 32,
      N24.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked25 : ∀ x : Fin 64,
    normalMask 25 x = true ↔ ∃ j : Fin 32,
      N25.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked26 : ∀ x : Fin 64,
    normalMask 26 x = true ↔ ∃ j : Fin 64,
      N26.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

theorem normalMask_mem (i : Fin 27) (x : Source) :
    normalMask i x.index = true ↔ x ∈ (states i).kernel := by
  fin_cases i
  · exact (normalMask_checked0 x.index).trans
      (N0.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked1 x.index).trans
      (N1.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked2 x.index).trans
      (N2.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked3 x.index).trans
      (N3.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked4 x.index).trans
      (N4.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked5 x.index).trans
      (N5.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked6 x.index).trans
      (N6.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked7 x.index).trans
      (N7.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked8 x.index).trans
      (N8.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked9 x.index).trans
      (N9.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked10 x.index).trans
      (N10.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked11 x.index).trans
      (N11.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked12 x.index).trans
      (N12.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked13 x.index).trans
      (N13.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked14 x.index).trans
      (N14.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked15 x.index).trans
      (N15.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked16 x.index).trans
      (N16.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked17 x.index).trans
      (N17.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked18 x.index).trans
      (N18.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked19 x.index).trans
      (N19.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked20 x.index).trans
      (N20.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked21 x.index).trans
      (N21.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked22 x.index).trans
      (N22.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked23 x.index).trans
      (N23.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked24 x.index).trans
      (N24.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked25 x.index).trans
      (N25.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked26 x.index).trans
      (N26.normalCertificate.mem_closure_iff x).symm

private def derivedWord0 : DerivedGeneratorWord (Fin 5) := .one
private def derivedWord1 : DerivedGeneratorWord (Fin 5) := .comm 0 3
private def derivedWord2 : DerivedGeneratorWord (Fin 5) := .comm 2 3
private def derivedWord3 : DerivedGeneratorWord (Fin 5) := .comm 3 4
private def derivedWord4 : DerivedGeneratorWord (Fin 5) := .mul derivedWord1 derivedWord2
private def derivedWord5 : DerivedGeneratorWord (Fin 5) := .mul derivedWord1 derivedWord3
private def derivedWord6 : DerivedGeneratorWord (Fin 5) := .mul derivedWord2 derivedWord3
private def derivedWord7 : DerivedGeneratorWord (Fin 5) := .mul derivedWord4 derivedWord3

private def derivedWords (j : Fin 3) : DerivedGeneratorWord (Fin 5) :=
  (if j.val < 1 then derivedWord1 else (if j.val < 2 then derivedWord6 else derivedWord2))

private theorem derivedWords_checked : ∀ j : Fin 3,
    (derivedWords j).eval generators = N5.normalGenerators j := by
  intro j
  fin_cases j <;> decide +kernel

private def generatorCommutatorRow (i j : Fin 5) : Fin 8 :=
  ((if i.val < 2 then (if i.val < 1 then #[7,7,7,2,2] else #[7,7,7,7,7]) else (if i.val < 3 then #[7,7,7,1,7] else (if i.val < 4 then #[2,7,1,7,6] else #[2,7,7,6,7]))) : Array (Fin 8))[j.val]!

private theorem generatorCommutators_checked : ∀ i j : Fin 5,
    ⁅generators i, generators j⁆ =
      (⟨N5.normalCertificate.rows (generatorCommutatorRow i j)⟩ : Source) := by
  decide +kernel

/-- N5 is identified with the actual derived subgroup in both directions. -/
theorem source_derived_eq : commutator Source = N5.kernel := by
  apply le_antisymm
  · apply commutator_le_of_generator_commutators N5.kernel generators generators_full
    intro i j
    rw [generatorCommutators_checked]
    exact binaryNormalRow_mem N5.normalCertificate _
  · change Subgroup.closure (Set.range N5.normalGenerators) ≤ commutator Source
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, rfl⟩
    rw [← derivedWords_checked j]
    exact (derivedWords j).eval_mem_commutator generators

theorem source_derived_state_eq : commutator Source = (states derivedIndex).kernel :=
  source_derived_eq

theorem source_derived_card : Nat.card (commutator Source) = 8 := by
  rw [source_derived_eq]
  exact N5.kernel_card

end SymmetricSubgroupAsymptotics.RDTBinaryNormal8T29

end

end

section

/-! Literal membership masks and the actual derived subgroup of 8T30.
Selected by export_lean_carrier_profiles_selected.py. Stored carrier profiles
are not proof inputs; every mask is bound to the same original elements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped commutatorElement
namespace SymmetricSubgroupAsymptotics.BinaryNormal8T30
local instance derivedMasksSourceGroup : Group Source := BinaryMenuCayley8T30.group

def derivedIndex : Fin 13 := 4

def sourceIndexEquiv : Fin 64 ≃ Source where
  toFun i := ⟨i⟩
  invFun x := x.index
  left_inv _ := rfl
  right_inv _ := rfl

/-- Membership in the same accepted 13 literal normal subgroups. -/
def normalMask (i : Fin 13) (x : Fin 64) : Bool :=
  ((if i.val < 6 then (if i.val < 3 then (if i.val < 1 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] else (if i.val < 2 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] else #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true])) else (if i.val < 4 then #[false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true] else (if i.val < 5 then #[false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true] else #[false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,true,false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,true]))) else (if i.val < 9 then (if i.val < 7 then #[false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true] else (if i.val < 8 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true] else #[false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true])) else (if i.val < 11 then (if i.val < 10 then #[true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true] else #[false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true]) else (if i.val < 12 then #[false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] else #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true])))) : Array Bool)[x.val]!

private theorem normalMask_checked0 : ∀ x : Fin 64,
    normalMask 0 x = true ↔ ∃ j : Fin 1,
      N0.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked1 : ∀ x : Fin 64,
    normalMask 1 x = true ↔ ∃ j : Fin 2,
      N1.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked2 : ∀ x : Fin 64,
    normalMask 2 x = true ↔ ∃ j : Fin 4,
      N2.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked3 : ∀ x : Fin 64,
    normalMask 3 x = true ↔ ∃ j : Fin 8,
      N3.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked4 : ∀ x : Fin 64,
    normalMask 4 x = true ↔ ∃ j : Fin 8,
      N4.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked5 : ∀ x : Fin 64,
    normalMask 5 x = true ↔ ∃ j : Fin 16,
      N5.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked6 : ∀ x : Fin 64,
    normalMask 6 x = true ↔ ∃ j : Fin 16,
      N6.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked7 : ∀ x : Fin 64,
    normalMask 7 x = true ↔ ∃ j : Fin 8,
      N7.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked8 : ∀ x : Fin 64,
    normalMask 8 x = true ↔ ∃ j : Fin 16,
      N8.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked9 : ∀ x : Fin 64,
    normalMask 9 x = true ↔ ∃ j : Fin 32,
      N9.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked10 : ∀ x : Fin 64,
    normalMask 10 x = true ↔ ∃ j : Fin 32,
      N10.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked11 : ∀ x : Fin 64,
    normalMask 11 x = true ↔ ∃ j : Fin 32,
      N11.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked12 : ∀ x : Fin 64,
    normalMask 12 x = true ↔ ∃ j : Fin 64,
      N12.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

theorem normalMask_mem (i : Fin 13) (x : Source) :
    normalMask i x.index = true ↔ x ∈ (states i).kernel := by
  fin_cases i
  · exact (normalMask_checked0 x.index).trans
      (N0.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked1 x.index).trans
      (N1.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked2 x.index).trans
      (N2.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked3 x.index).trans
      (N3.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked4 x.index).trans
      (N4.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked5 x.index).trans
      (N5.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked6 x.index).trans
      (N6.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked7 x.index).trans
      (N7.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked8 x.index).trans
      (N8.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked9 x.index).trans
      (N9.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked10 x.index).trans
      (N10.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked11 x.index).trans
      (N11.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked12 x.index).trans
      (N12.normalCertificate.mem_closure_iff x).symm

private def derivedWord0 : DerivedGeneratorWord (Fin 3) := .one
private def derivedWord1 : DerivedGeneratorWord (Fin 3) := .comm 0 1
private def derivedWord2 : DerivedGeneratorWord (Fin 3) := .comm 0 2
private def derivedWord3 : DerivedGeneratorWord (Fin 3) := .comm 1 2
private def derivedWord4 : DerivedGeneratorWord (Fin 3) := .comm 2 1
private def derivedWord5 : DerivedGeneratorWord (Fin 3) := .mul derivedWord1 derivedWord2
private def derivedWord6 : DerivedGeneratorWord (Fin 3) := .mul derivedWord1 derivedWord3
private def derivedWord7 : DerivedGeneratorWord (Fin 3) := .mul derivedWord1 derivedWord4

private def derivedWords (j : Fin 2) : DerivedGeneratorWord (Fin 3) :=
  (if j.val < 1 then derivedWord6 else derivedWord2)

private theorem derivedWords_checked : ∀ j : Fin 2,
    (derivedWords j).eval generators = N4.normalGenerators j := by
  intro j
  fin_cases j <;> decide +kernel

private def generatorCommutatorRow (i j : Fin 3) : Fin 8 :=
  ((if i.val < 1 then #[7,6,3] else (if i.val < 2 then #[6,7,1] else #[3,4,7])) : Array (Fin 8))[j.val]!

private theorem generatorCommutators_checked : ∀ i j : Fin 3,
    ⁅generators i, generators j⁆ =
      (⟨N4.normalCertificate.rows (generatorCommutatorRow i j)⟩ : Source) := by
  decide +kernel

/-- N4 is identified with the actual derived subgroup in both directions. -/
theorem source_derived_eq : commutator Source = N4.kernel := by
  apply le_antisymm
  · apply commutator_le_of_generator_commutators N4.kernel generators generators_full
    intro i j
    rw [generatorCommutators_checked]
    exact binaryNormalRow_mem N4.normalCertificate _
  · change Subgroup.closure (Set.range N4.normalGenerators) ≤ commutator Source
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, rfl⟩
    rw [← derivedWords_checked j]
    exact (derivedWords j).eval_mem_commutator generators

theorem source_derived_state_eq : commutator Source = (states derivedIndex).kernel :=
  source_derived_eq

theorem source_derived_card : Nat.card (commutator Source) = 8 := by
  rw [source_derived_eq]
  exact N4.kernel_card

end SymmetricSubgroupAsymptotics.BinaryNormal8T30

end

end

section

/-! Literal membership masks and the actual derived subgroup of 8T31.
Selected by export_lean_carrier_profiles_selected.py. Stored carrier profiles
are not proof inputs; every mask is bound to the same original elements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped commutatorElement
namespace SymmetricSubgroupAsymptotics.RDTBinaryNormal8T31
local instance derivedMasksSourceGroup : Group Source := BinaryMenuCayley8T31.group

def derivedIndex : Fin 27 := 7

def sourceIndexEquiv : Fin 64 ≃ Source where
  toFun i := ⟨i⟩
  invFun x := x.index
  left_inv _ := rfl
  right_inv _ := rfl

/-- Membership in the same accepted 27 literal normal subgroups. -/
def normalMask (i : Fin 27) (x : Fin 64) : Bool :=
  ((if i.val < 13 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] else (if i.val < 2 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] else #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true])) else (if i.val < 4 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true] else (if i.val < 5 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true] else #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true]))) else (if i.val < 9 then (if i.val < 7 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true] else (if i.val < 8 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true] else #[false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true])) else (if i.val < 11 then (if i.val < 10 then #[false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true] else #[true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true]) else (if i.val < 12 then #[false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true] else #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true])))) else (if i.val < 20 then (if i.val < 16 then (if i.val < 14 then #[true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true] else (if i.val < 15 then #[false,true,true,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true] else #[false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true])) else (if i.val < 18 then (if i.val < 17 then #[false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true] else #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true]) else (if i.val < 19 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] else #[true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true]))) else (if i.val < 23 then (if i.val < 21 then #[false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true] else (if i.val < 22 then #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] else #[true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true])) else (if i.val < 25 then (if i.val < 24 then #[true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true] else #[false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true]) else (if i.val < 26 then #[false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true] else #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]))))) : Array Bool)[x.val]!

private theorem normalMask_checked0 : ∀ x : Fin 64,
    normalMask 0 x = true ↔ ∃ j : Fin 1,
      N0.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked1 : ∀ x : Fin 64,
    normalMask 1 x = true ↔ ∃ j : Fin 2,
      N1.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked2 : ∀ x : Fin 64,
    normalMask 2 x = true ↔ ∃ j : Fin 4,
      N2.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked3 : ∀ x : Fin 64,
    normalMask 3 x = true ↔ ∃ j : Fin 4,
      N3.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked4 : ∀ x : Fin 64,
    normalMask 4 x = true ↔ ∃ j : Fin 4,
      N4.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked5 : ∀ x : Fin 64,
    normalMask 5 x = true ↔ ∃ j : Fin 8,
      N5.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked6 : ∀ x : Fin 64,
    normalMask 6 x = true ↔ ∃ j : Fin 8,
      N6.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked7 : ∀ x : Fin 64,
    normalMask 7 x = true ↔ ∃ j : Fin 8,
      N7.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked8 : ∀ x : Fin 64,
    normalMask 8 x = true ↔ ∃ j : Fin 8,
      N8.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked9 : ∀ x : Fin 64,
    normalMask 9 x = true ↔ ∃ j : Fin 8,
      N9.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked10 : ∀ x : Fin 64,
    normalMask 10 x = true ↔ ∃ j : Fin 8,
      N10.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked11 : ∀ x : Fin 64,
    normalMask 11 x = true ↔ ∃ j : Fin 8,
      N11.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked12 : ∀ x : Fin 64,
    normalMask 12 x = true ↔ ∃ j : Fin 16,
      N12.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked13 : ∀ x : Fin 64,
    normalMask 13 x = true ↔ ∃ j : Fin 16,
      N13.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked14 : ∀ x : Fin 64,
    normalMask 14 x = true ↔ ∃ j : Fin 16,
      N14.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked15 : ∀ x : Fin 64,
    normalMask 15 x = true ↔ ∃ j : Fin 16,
      N15.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked16 : ∀ x : Fin 64,
    normalMask 16 x = true ↔ ∃ j : Fin 16,
      N16.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked17 : ∀ x : Fin 64,
    normalMask 17 x = true ↔ ∃ j : Fin 16,
      N17.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked18 : ∀ x : Fin 64,
    normalMask 18 x = true ↔ ∃ j : Fin 16,
      N18.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked19 : ∀ x : Fin 64,
    normalMask 19 x = true ↔ ∃ j : Fin 32,
      N19.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked20 : ∀ x : Fin 64,
    normalMask 20 x = true ↔ ∃ j : Fin 32,
      N20.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked21 : ∀ x : Fin 64,
    normalMask 21 x = true ↔ ∃ j : Fin 32,
      N21.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked22 : ∀ x : Fin 64,
    normalMask 22 x = true ↔ ∃ j : Fin 32,
      N22.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked23 : ∀ x : Fin 64,
    normalMask 23 x = true ↔ ∃ j : Fin 32,
      N23.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked24 : ∀ x : Fin 64,
    normalMask 24 x = true ↔ ∃ j : Fin 32,
      N24.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked25 : ∀ x : Fin 64,
    normalMask 25 x = true ↔ ∃ j : Fin 32,
      N25.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

private theorem normalMask_checked26 : ∀ x : Fin 64,
    normalMask 26 x = true ↔ ∃ j : Fin 64,
      N26.normalCertificate.rows j = x :=
  (Fin.addCases (m := 32) (n := 32) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)) (Fin.addCases (m := 16) (n := 16) (by decide +kernel) (by decide +kernel)))

theorem normalMask_mem (i : Fin 27) (x : Source) :
    normalMask i x.index = true ↔ x ∈ (states i).kernel := by
  fin_cases i
  · exact (normalMask_checked0 x.index).trans
      (N0.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked1 x.index).trans
      (N1.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked2 x.index).trans
      (N2.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked3 x.index).trans
      (N3.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked4 x.index).trans
      (N4.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked5 x.index).trans
      (N5.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked6 x.index).trans
      (N6.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked7 x.index).trans
      (N7.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked8 x.index).trans
      (N8.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked9 x.index).trans
      (N9.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked10 x.index).trans
      (N10.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked11 x.index).trans
      (N11.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked12 x.index).trans
      (N12.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked13 x.index).trans
      (N13.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked14 x.index).trans
      (N14.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked15 x.index).trans
      (N15.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked16 x.index).trans
      (N16.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked17 x.index).trans
      (N17.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked18 x.index).trans
      (N18.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked19 x.index).trans
      (N19.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked20 x.index).trans
      (N20.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked21 x.index).trans
      (N21.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked22 x.index).trans
      (N22.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked23 x.index).trans
      (N23.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked24 x.index).trans
      (N24.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked25 x.index).trans
      (N25.normalCertificate.mem_closure_iff x).symm
  · exact (normalMask_checked26 x.index).trans
      (N26.normalCertificate.mem_closure_iff x).symm

private def derivedWord0 : DerivedGeneratorWord (Fin 3) := .one
private def derivedWord1 : DerivedGeneratorWord (Fin 3) := .comm 0 1
private def derivedWord2 : DerivedGeneratorWord (Fin 3) := .comm 0 2
private def derivedWord3 : DerivedGeneratorWord (Fin 3) := .mul derivedWord1 derivedWord2
private def derivedWord4 : DerivedGeneratorWord (Fin 3) := .conj 2 derivedWord1
private def derivedWord5 : DerivedGeneratorWord (Fin 3) := .conj 1 derivedWord2
private def derivedWord6 : DerivedGeneratorWord (Fin 3) := .conj 1 derivedWord3
private def derivedWord7 : DerivedGeneratorWord (Fin 3) := .mul derivedWord4 derivedWord1

private def derivedWords (j : Fin 3) : DerivedGeneratorWord (Fin 3) :=
  (if j.val < 1 then derivedWord7 else (if j.val < 2 then derivedWord6 else derivedWord2))

private theorem derivedWords_checked : ∀ j : Fin 3,
    (derivedWords j).eval generators = N7.normalGenerators j := by
  intro j
  fin_cases j <;> decide +kernel

private def generatorCommutatorRow (i j : Fin 3) : Fin 8 :=
  ((if i.val < 1 then #[7,3,2] else (if i.val < 2 then #[3,7,7] else #[2,7,7])) : Array (Fin 8))[j.val]!

private theorem generatorCommutators_checked : ∀ i j : Fin 3,
    ⁅generators i, generators j⁆ =
      (⟨N7.normalCertificate.rows (generatorCommutatorRow i j)⟩ : Source) := by
  decide +kernel

/-- N7 is identified with the actual derived subgroup in both directions. -/
theorem source_derived_eq : commutator Source = N7.kernel := by
  apply le_antisymm
  · apply commutator_le_of_generator_commutators N7.kernel generators generators_full
    intro i j
    rw [generatorCommutators_checked]
    exact binaryNormalRow_mem N7.normalCertificate _
  · change Subgroup.closure (Set.range N7.normalGenerators) ≤ commutator Source
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, rfl⟩
    rw [← derivedWords_checked j]
    exact (derivedWords j).eval_mem_commutator generators

theorem source_derived_state_eq : commutator Source = (states derivedIndex).kernel :=
  source_derived_eq

theorem source_derived_card : Nat.card (commutator Source) = 8 := by
  rw [source_derived_eq]
  exact N7.kernel_card

end SymmetricSubgroupAsymptotics.RDTBinaryNormal8T31

end

end
