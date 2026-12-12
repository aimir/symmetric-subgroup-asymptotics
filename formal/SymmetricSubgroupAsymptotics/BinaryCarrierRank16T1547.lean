module

public import SymmetricSubgroupAsymptotics.DerivedWordCentralizerCertificate
public import SymmetricSubgroupAsymptotics.PrimeNormalHeadCentralizer
public import SymmetricSubgroupAsymptotics.BinaryCarrierDerivedOrder16T1547

@[expose] public section

/-! A selected centralizer inside the actual derived subgroup bounds the
relative heads of all original normal subgroups in that derived subgroup.
The original conjugator uses Lean tuple indices [0, 3]. The checked
derived-word certificate supplies every actual derived row; the finite
implication below covers every row commuting with that same conjugator.
No normal subgroup enumeration or ambient-group table is imported. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section

namespace SymmetricSubgroupAsymptotics.BinaryCarrierRank16T1547

abbrev Original := BinaryCarrierDerivedOrder16T1547.Original

def conjugator : Original :=
  closureGenerators BinaryActionData16.node1547Generators 0 * closureGenerators BinaryActionData16.node1547Generators 3

private def ambientConjugator : Equiv.Perm (Fin 16) :=
  BinaryActionData16.node1547Generators 0 * BinaryActionData16.node1547Generators 3

private theorem conjugator_coe :
    (conjugator : Equiv.Perm (Fin 16)) = ambientConjugator := rfl

private def select (j : Fin 8) : Fin 64 :=
  ![0, 9, 11, 47, 48, 56, 58, 59] j

private def code (i : Fin 64) : Fin 8 :=
  ![0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 2, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 3,
    4, 0, 0, 0, 0, 0, 0, 0,
    5, 0, 6, 7, 0, 0, 0, 0] i

private theorem row_cover : ∀ i : Fin 64,
    (∀ x : Fin 16,
      BinaryCarrierDerivedOrder16T1547.ambientRows i (ambientConjugator x) =
        ambientConjugator (BinaryCarrierDerivedOrder16T1547.ambientRows i x)) →
    select (code i) = i := by
  decide +kernel

/-- This is the literal centralizer intersection inside the original action. -/
theorem centralizer_card_le :
    Nat.card ↥(commutator Original ⊓
      Subgroup.centralizer ({conjugator} : Set Original)) ≤ 8 := by
  apply BinaryCarrierDerivedOrder16T1547.certificate.card_centralizer_le_of_pointwise_row_code
    conjugator select code
  intro i hi
  apply row_cover i
  intro x
  simpa only [BinaryCarrierDerivedOrder16T1547.certificate_elements_coe,
    conjugator_coe] using hi x

/-- The maximum includes every subgroup normal under the whole original group. -/
theorem derivedNormalRank_le : primeDerivedNormalRank 2 Original ≤ 3 := by
  apply primeDerivedNormalRank_le_of_centralizer_card_le 2 conjugator 3
  simpa only [show (2 : ℕ) ^ 3 = 8 from by decide] using centralizer_card_le

end SymmetricSubgroupAsymptotics.BinaryCarrierRank16T1547
