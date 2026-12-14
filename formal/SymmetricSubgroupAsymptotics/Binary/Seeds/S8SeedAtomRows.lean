import SymmetricSubgroupAsymptotics.Binary.FiniteSeedAtomJoinRows
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8SeedLowNormalizer
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8SeedLowJoin
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8SeedLowJoin_Escape
import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightSeedTransitivity
import SymmetricSubgroupAsymptotics.Binary.PermutationPrimePowerSeedEscape
import Mathlib.Data.Fintype.Powerset
import SymmetricSubgroupAsymptotics.Binary.Seeds.S8Seed29LowConjugacy
section

/-! Four actual order-24 atoms form a square. Adjacent joins are the four
displayed low rows; either opposite pair contains an actual larger binary
subgroup. Finite joins and normalizer transport retain original points. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed4AtomRows
open S8Seed4LeftCosets S8Seed4LowModels

abbrev Escape (W : Subgroup Ambient) : Prop :=
  PermutationPrimePowerSeedEscape.ContainsAbove 2 8 W

def atoms : Fin 4 → Subgroup Ambient := ![rows 2, rows 4, rows 6, rows 8]
def joined (s : Finset (Fin 4)) : Subgroup Ambient :=
  FiniteSeedAtomJoinRows.rows H atoms s

theorem seed_le_atom (i : Fin 4) : H ≤ atoms i := by
  fin_cases i
  · exact seed_le 2
  · exact seed_le 4
  · exact seed_le 6
  · exact seed_le 8

theorem joined_empty : joined ∅ = rows 0 :=
  (FiniteSeedAtomJoinRows.empty H atoms).trans rows_zero.symm

theorem joined_singleton (i : Fin 4) : joined {i} = atoms i := by
  simp only [joined, FiniteSeedAtomJoinRows.rows, Finset.sup_singleton]
  exact sup_eq_right.mpr (seed_le_atom i)

theorem joined_union (s t : Finset (Fin 4)) : joined s ⊔ joined t = joined (s ∪ t) :=
  FiniteSeedAtomJoinRows.union H atoms s t

theorem join2_8 : rows 2 ⊔ rows 8 = rows 7 := by
  have h := congrArg (fun W : Subgroup Ambient =>
    MulAut.conj S8Seed4NormalizerRoots.normalizer • W) S8Seed4LowJoin2_4.join_eq
  dsimp -failIfUnchanged only at h
  rw [Subgroup.smul_sup, S8Seed4LowNormalizer2.normalizer_image,
    S8Seed4LowNormalizer4.normalizer_image, S8Seed4LowNormalizer1.normalizer_image] at h
  exact h

theorem join6_8 : rows 6 ⊔ rows 8 = rows 5 := by
  have h := congrArg (fun W : Subgroup Ambient =>
    MulAut.conj S8Seed4NormalizerRoots.normalizer • W) S8Seed4LowJoin4_6.join_eq
  dsimp -failIfUnchanged only at h
  rw [Subgroup.smul_sup, S8Seed4LowNormalizer4.normalizer_image,
    S8Seed4LowNormalizer6.normalizer_image, S8Seed4LowNormalizer3.normalizer_image] at h
  simpa only [sup_comm] using! h

theorem joined_pair01 : joined {0, 1} = rows 1 := by
  have h := joined_union {0} {1}
  rw [Finset.singleton_union, joined_singleton, joined_singleton] at h
  change rows 2 ⊔ rows 4 = joined {0, 1} at h
  exact h.symm.trans S8Seed4LowJoin2_4.join_eq

theorem joined_pair12 : joined {1, 2} = rows 3 := by
  have h := joined_union {1} {2}
  rw [Finset.singleton_union, joined_singleton, joined_singleton] at h
  change rows 4 ⊔ rows 6 = joined {1, 2} at h
  exact h.symm.trans S8Seed4LowJoin4_6.join_eq

theorem joined_pair23 : joined {2, 3} = rows 5 := by
  have h := joined_union {2} {3}
  rw [Finset.singleton_union, joined_singleton, joined_singleton] at h
  change rows 6 ⊔ rows 8 = joined {2, 3} at h
  exact h.symm.trans join6_8

theorem joined_pair03 : joined {0, 3} = rows 7 := by
  have h := joined_union {0} {3}
  rw [Finset.singleton_union, joined_singleton, joined_singleton] at h
  change rows 2 ⊔ rows 8 = joined {0, 3} at h
  exact h.symm.trans join2_8

def atomPermutation : Fin 4 → Fin 4 := ![0, 3, 2, 1]

theorem conjugates_atoms (i : Fin 4) :
    MulAut.conj S8Seed4NormalizerRoots.normalizer • atoms i = atoms (atomPermutation i) := by
  fin_cases i
  · exact S8Seed4LowNormalizer2.normalizer_image
  · exact S8Seed4LowNormalizer4.normalizer_image
  · exact S8Seed4LowNormalizer6.normalizer_image
  · exact S8Seed4LowNormalizer8.normalizer_image

theorem conjugates_joined (s : Finset (Fin 4)) :
    MulAut.conj S8Seed4NormalizerRoots.normalizer • joined s = joined (s.image atomPermutation) :=
  FiniteSeedAtomJoinRows.conjugated H atoms S8Seed4NormalizerRoots.normalizer
    atomPermutation S8Seed4NormalizerRoots.normalizes_seed conjugates_atoms s

theorem model_is_joined (i : Fin 9) : ∃ s : Finset (Fin 4), rows i = joined s := by
  fin_cases i
  · exact ⟨∅, joined_empty.symm⟩
  · exact ⟨{0, 1}, joined_pair01.symm⟩
  · exact ⟨{0}, (joined_singleton 0).symm⟩
  · exact ⟨{1, 2}, joined_pair12.symm⟩
  · exact ⟨{1}, (joined_singleton 1).symm⟩
  · exact ⟨{2, 3}, joined_pair23.symm⟩
  · exact ⟨{2}, (joined_singleton 2).symm⟩
  · exact ⟨{0, 3}, joined_pair03.symm⟩
  · exact ⟨{3}, (joined_singleton 3).symm⟩

theorem escape26 : Escape (rows 2 ⊔ rows 6) := by
  refine ⟨S8Seed4LowJoin2_6Escape.extendedSeed,
    S8Seed4LowJoin2_6Escape.extended_le_join,
    S8Seed4LowJoin2_6Escape.extended_isPGroup, ?_,
    S8Seed4LowJoin2_6Escape.extended_card_gt⟩
  exact permutationSubgroupTransitive_mono H _ le_sup_left BinaryEightSeed4Transitivity.transitive

theorem escape48 : Escape (rows 4 ⊔ rows 8) := by
  refine ⟨S8Seed4LowJoin4_8Escape.extendedSeed,
    S8Seed4LowJoin4_8Escape.extended_le_join,
    S8Seed4LowJoin4_8Escape.extended_isPGroup, ?_,
    S8Seed4LowJoin4_8Escape.extended_card_gt⟩
  exact permutationSubgroupTransitive_mono H _ le_sup_left BinaryEightSeed4Transitivity.transitive

theorem atom_le_joined (s : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ s) : atoms i ≤ joined s :=
  (Finset.le_sup hi).trans le_sup_right

theorem joined_is_model_or_escape (s : Finset (Fin 4)) :
    (∃ i : Fin 9, joined s = rows i) ∨ Escape (joined s) := by
  by_cases h02 : (0 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s
  · right
    exact PermutationPrimePowerSeedEscape.mono 2 8 _ _
      (sup_le (atom_le_joined s 0 h02.1) (atom_le_joined s 2 h02.2)) escape26
  by_cases h13 : (1 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s
  · right
    exact PermutationPrimePowerSeedEscape.mono 2 8 _ _
      (sup_le (atom_le_joined s 1 h13.1) (atom_le_joined s 3 h13.2)) escape48
  left
  by_cases h0 : (0 : Fin 4) ∈ s
  · have h2 : (2 : Fin 4) ∉ s := fun h => h02 ⟨h0, h⟩
    by_cases h1 : (1 : Fin 4) ∈ s
    · have h3 : (3 : Fin 4) ∉ s := fun h => h13 ⟨h1, h⟩
      have hs : s = {0, 1} := by ext i; fin_cases i <;> simp_all
      exact ⟨1, (congrArg joined hs).trans joined_pair01⟩
    · by_cases h3 : (3 : Fin 4) ∈ s
      · have hs : s = {0, 3} := by ext i; fin_cases i <;> simp_all
        exact ⟨7, (congrArg joined hs).trans joined_pair03⟩
      · have hs : s = {0} := by ext i; fin_cases i <;> simp_all
        exact ⟨2, (congrArg joined hs).trans (joined_singleton 0)⟩
  · by_cases h2 : (2 : Fin 4) ∈ s
    · by_cases h1 : (1 : Fin 4) ∈ s
      · have h3 : (3 : Fin 4) ∉ s := fun h => h13 ⟨h1, h⟩
        have hs : s = {1, 2} := by ext i; fin_cases i <;> simp_all
        exact ⟨3, (congrArg joined hs).trans joined_pair12⟩
      · by_cases h3 : (3 : Fin 4) ∈ s
        · have hs : s = {2, 3} := by ext i; fin_cases i <;> simp_all
          exact ⟨5, (congrArg joined hs).trans joined_pair23⟩
        · have hs : s = {2} := by ext i; fin_cases i <;> simp_all
          exact ⟨6, (congrArg joined hs).trans (joined_singleton 2)⟩
    · by_cases h1 : (1 : Fin 4) ∈ s
      · have h3 : (3 : Fin 4) ∉ s := fun h => h13 ⟨h1, h⟩
        have hs : s = {1} := by ext i; fin_cases i <;> simp_all
        exact ⟨4, (congrArg joined hs).trans (joined_singleton 1)⟩
      · by_cases h3 : (3 : Fin 4) ∈ s
        · have hs : s = {3} := by ext i; fin_cases i <;> simp_all
          exact ⟨8, (congrArg joined hs).trans (joined_singleton 3)⟩
        · have hs : s = ∅ := by ext i; fin_cases i <;> simp_all
          exact ⟨0, (congrArg joined hs).trans joined_empty⟩

end SymmetricSubgroupAsymptotics.S8Seed4AtomRows
end

end

section

/-! Four actual low atoms. Any two distinct atoms contain an actual larger
binary subgroup. Four ordinary-word escape packets and normalizer transport
suffice; no low-row order recognition or complete join table is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5AtomRows
open S8Seed5LeftCosets S8Seed5LowModels

abbrev Escape (W : Subgroup Ambient) : Prop :=
  PermutationPrimePowerSeedEscape.ContainsAbove 2 8 W

def atoms : Fin 4 → Subgroup Ambient := ![rows 1, rows 2, rows 3, rows 4]
def joined (s : Finset (Fin 4)) : Subgroup Ambient :=
  FiniteSeedAtomJoinRows.rows H atoms s

theorem seed_le_atom (i : Fin 4) : H ≤ atoms i := by
  fin_cases i
  · exact seed_le 1
  · exact seed_le 2
  · exact seed_le 3
  · exact seed_le 4

theorem joined_empty : joined ∅ = rows 0 :=
  (FiniteSeedAtomJoinRows.empty H atoms).trans rows_zero.symm

theorem joined_singleton (i : Fin 4) : joined {i} = atoms i := by
  simp only [joined, FiniteSeedAtomJoinRows.rows, Finset.sup_singleton]
  exact sup_eq_right.mpr (seed_le_atom i)

theorem joined_union (s t : Finset (Fin 4)) : joined s ⊔ joined t = joined (s ∪ t) :=
  FiniteSeedAtomJoinRows.union H atoms s t

def atomPermutation : Fin 4 → Fin 4 := ![1, 0, 3, 2]

theorem conjugates_atoms (i : Fin 4) :
    MulAut.conj S8Seed5NormalizerRoots.normalizer • atoms i = atoms (atomPermutation i) := by
  fin_cases i
  · exact S8Seed5LowNormalizer1.normalizer_image
  · exact S8Seed5LowNormalizer2.normalizer_image
  · exact S8Seed5LowNormalizer3.normalizer_image
  · exact S8Seed5LowNormalizer4.normalizer_image

theorem conjugates_joined (s : Finset (Fin 4)) :
    MulAut.conj S8Seed5NormalizerRoots.normalizer • joined s = joined (s.image atomPermutation) :=
  FiniteSeedAtomJoinRows.conjugated H atoms S8Seed5NormalizerRoots.normalizer
    atomPermutation S8Seed5NormalizerRoots.normalizes_seed conjugates_atoms s

theorem model_is_joined (i : Fin 5) : ∃ s : Finset (Fin 4), rows i = joined s := by
  fin_cases i
  · exact ⟨∅, joined_empty.symm⟩
  · exact ⟨{0}, (joined_singleton 0).symm⟩
  · exact ⟨{1}, (joined_singleton 1).symm⟩
  · exact ⟨{2}, (joined_singleton 2).symm⟩
  · exact ⟨{3}, (joined_singleton 3).symm⟩

theorem escape12 : Escape (rows 1 ⊔ rows 2) := by
  refine ⟨S8Seed5LowJoin1_2Escape.extendedSeed,
    S8Seed5LowJoin1_2Escape.extended_le_join,
    S8Seed5LowJoin1_2Escape.extended_isPGroup, ?_,
    S8Seed5LowJoin1_2Escape.extended_card_gt⟩
  exact permutationSubgroupTransitive_mono H _ le_sup_left BinaryEightSeed5Transitivity.transitive

theorem escape13 : Escape (rows 1 ⊔ rows 3) := by
  refine ⟨S8Seed5LowJoin1_3Escape.extendedSeed,
    S8Seed5LowJoin1_3Escape.extended_le_join,
    S8Seed5LowJoin1_3Escape.extended_isPGroup, ?_,
    S8Seed5LowJoin1_3Escape.extended_card_gt⟩
  exact permutationSubgroupTransitive_mono H _ le_sup_left BinaryEightSeed5Transitivity.transitive

theorem escape14 : Escape (rows 1 ⊔ rows 4) := by
  refine ⟨S8Seed5LowJoin1_4Escape.extendedSeed,
    S8Seed5LowJoin1_4Escape.extended_le_join,
    S8Seed5LowJoin1_4Escape.extended_isPGroup, ?_,
    S8Seed5LowJoin1_4Escape.extended_card_gt⟩
  exact permutationSubgroupTransitive_mono H _ le_sup_left BinaryEightSeed5Transitivity.transitive

theorem escape34 : Escape (rows 3 ⊔ rows 4) := by
  refine ⟨S8Seed5LowJoin3_4Escape.extendedSeed,
    S8Seed5LowJoin3_4Escape.extended_le_join,
    S8Seed5LowJoin3_4Escape.extended_isPGroup, ?_,
    S8Seed5LowJoin3_4Escape.extended_card_gt⟩
  exact permutationSubgroupTransitive_mono H _ le_sup_left BinaryEightSeed5Transitivity.transitive

theorem escape23 : Escape (rows 2 ⊔ rows 3) := by
  have h := PermutationPrimePowerSeedEscape.conjugate 2 8
    S8Seed5NormalizerRoots.normalizer _ escape14
  rw [Subgroup.smul_sup, S8Seed5LowNormalizer1.normalizer_image,
    S8Seed5LowNormalizer4.normalizer_image] at h
  exact h

theorem escape24 : Escape (rows 2 ⊔ rows 4) := by
  have h := PermutationPrimePowerSeedEscape.conjugate 2 8
    S8Seed5NormalizerRoots.normalizer _ escape13
  rw [Subgroup.smul_sup, S8Seed5LowNormalizer1.normalizer_image,
    S8Seed5LowNormalizer3.normalizer_image] at h
  exact h

theorem escape_distinct (i j : Fin 4) (hij : i ≠ j) : Escape (atoms i ⊔ atoms j) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact escape12
  · exact escape13
  · exact escape14
  · change Escape (rows 2 ⊔ rows 1)
    simpa only [sup_comm] using! escape12
  · exact (hij rfl).elim
  · exact escape23
  · exact escape24
  · change Escape (rows 3 ⊔ rows 1)
    simpa only [sup_comm] using! escape13
  · change Escape (rows 3 ⊔ rows 2)
    simpa only [sup_comm] using! escape23
  · exact (hij rfl).elim
  · exact escape34
  · change Escape (rows 4 ⊔ rows 1)
    simpa only [sup_comm] using! escape14
  · change Escape (rows 4 ⊔ rows 2)
    simpa only [sup_comm] using! escape24
  · change Escape (rows 4 ⊔ rows 3)
    simpa only [sup_comm] using! escape34
  · exact (hij rfl).elim

theorem atom_le_joined (s : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ s) : atoms i ≤ joined s :=
  (Finset.le_sup hi).trans le_sup_right

theorem joined_is_model_or_escape (s : Finset (Fin 4)) :
    (∃ i : Fin 5, joined s = rows i) ∨ Escape (joined s) := by
  classical
  by_cases hempty : s = ∅
  · exact Or.inl ⟨0, (congrArg joined hempty).trans joined_empty⟩
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  by_cases hone : s = {a}
  · left
    fin_cases a
    · exact ⟨1, (congrArg joined hone).trans (joined_singleton 0)⟩
    · exact ⟨2, (congrArg joined hone).trans (joined_singleton 1)⟩
    · exact ⟨3, (congrArg joined hone).trans (joined_singleton 2)⟩
    · exact ⟨4, (congrArg joined hone).trans (joined_singleton 3)⟩
  have hexists : ∃ b ∈ s, b ≠ a := by
    by_contra hn
    apply hone
    ext b
    constructor
    · intro hb
      have hba : b = a := by
        by_contra hne
        exact hn ⟨b, hb, hne⟩
      exact Finset.mem_singleton.mpr hba
    · intro hb
      rcases Finset.mem_singleton.mp hb with rfl
      exact ha
  obtain ⟨b, hb, hba⟩ := hexists
  right
  exact PermutationPrimePowerSeedEscape.mono 2 8 _ _
    (sup_le (atom_le_joined s a ha) (atom_le_joined s b hb)) (escape_distinct a b hba.symm)

end SymmetricSubgroupAsymptotics.S8Seed5AtomRows
end

end

section

/-! The low family is the finite joins of two actual atom subgroups.
One ordinary-word join identifies their top; join closure is finite-set
union, and the selected normalizer fixes both actual atoms. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed18AtomRows
open S8Seed18LeftCosets S8Seed18LowModels

def atoms : Fin 2 → Subgroup Ambient := ![rows 2, rows 3]

def joined (s : Finset (Fin 2)) : Subgroup Ambient :=
  FiniteSeedAtomJoinRows.rows H atoms s

theorem seed_le_atom (i : Fin 2) : H ≤ atoms i := by
  fin_cases i
  · exact S8Seed18LowModels.seed_le 2
  · exact S8Seed18LowModels.seed_le 3

theorem joined_empty : joined ∅ = rows 0 :=
  (FiniteSeedAtomJoinRows.empty H atoms).trans rows_zero.symm

theorem joined_singleton (i : Fin 2) : joined {i} = atoms i := by
  simp only [joined, FiniteSeedAtomJoinRows.rows, Finset.sup_singleton]
  exact sup_eq_right.mpr (seed_le_atom i)

theorem joined_union (s t : Finset (Fin 2)) : joined s ⊔ joined t = joined (s ∪ t) :=
  FiniteSeedAtomJoinRows.union H atoms s t

theorem joined_pair : joined {0, 1} = rows 1 := by
  have h := joined_union {0} {1}
  rw [Finset.singleton_union, joined_singleton, joined_singleton] at h
  change rows 2 ⊔ rows 3 = joined {0, 1} at h
  exact h.symm.trans S8Seed18LowJoin2_3.exact_eq

theorem conjugates_atoms (i : Fin 2) :
    MulAut.conj S8Seed18NormalizerRoots.normalizer • atoms i = atoms i := by
  fin_cases i
  · exact S8Seed18LowNormalizer2.exact_eq
  · exact S8Seed18LowNormalizer3.exact_eq

theorem conjugates_joined (s : Finset (Fin 2)) :
    MulAut.conj S8Seed18NormalizerRoots.normalizer • joined s = joined s := by
  have h := FiniteSeedAtomJoinRows.conjugated H atoms S8Seed18NormalizerRoots.normalizer
    (fun i => i) S8Seed18NormalizerRoots.normalizes_seed conjugates_atoms s
  simpa only [joined, Finset.image_id'] using! h

theorem model_is_joined (i : Fin 4) : ∃ s : Finset (Fin 2), rows i = joined s := by
  fin_cases i
  · exact ⟨∅, joined_empty.symm⟩
  · exact ⟨{0, 1}, joined_pair.symm⟩
  · exact ⟨{0}, (joined_singleton 0).symm⟩
  · exact ⟨{1}, (joined_singleton 1).symm⟩

private theorem finset_ext_two (s t : Finset (Fin 2))
    (h0 : (0 ∈ s ↔ 0 ∈ t)) (h1 : (1 ∈ s ↔ 1 ∈ t)) : s = t := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem joined_is_model (s : Finset (Fin 2)) : ∃ i : Fin 4, joined s = rows i := by
  by_cases h0 : (0 : Fin 2) ∈ s
  · by_cases h1 : (1 : Fin 2) ∈ s
    · have hs : s = {0, 1} := finset_ext_two _ _ (by simp [h0]) (by simp [h1])
      exact ⟨1, (congrArg joined hs).trans joined_pair⟩
    · have hs : s = {0} := finset_ext_two _ _ (by simp [h0]) (by simp [h1])
      exact ⟨2, (congrArg joined hs).trans (joined_singleton 0)⟩
  · by_cases h1 : (1 : Fin 2) ∈ s
    · have hs : s = {1} := finset_ext_two _ _ (by simp [h0]) (by simp [h1])
      exact ⟨3, (congrArg joined hs).trans (joined_singleton 1)⟩
    · have hs : s = ∅ := finset_ext_two _ _ (by simp [h0]) (by simp [h1])
      exact ⟨0, (congrArg joined hs).trans joined_empty⟩

end SymmetricSubgroupAsymptotics.S8Seed18AtomRows
end

end

section

/-! The low family is the set of joins of three actual atom subgroups.
Three ordinary-word join equations identify all its literal models.
Join closure follows from finite-set union; no64-case table is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed29AtomRows
open S8Seed29LeftCosets S8Seed29LowModels

def atoms : Fin 3 → Subgroup Ambient := ![rows 4, rows 5, rows 7]

def joined (s : Finset (Fin 3)) : Subgroup Ambient :=
  FiniteSeedAtomJoinRows.rows H atoms s

theorem seed_le_atom (i : Fin 3) : H ≤ atoms i := by
  fin_cases i
  · exact S8Seed29LowConjugacy.seed_le 4
  · exact S8Seed29LowConjugacy.seed_le 5
  · exact S8Seed29LowConjugacy.seed_le 7

theorem joined_empty : joined ∅ = rows 0 :=
  (FiniteSeedAtomJoinRows.empty H atoms).trans rows_zero.symm

theorem joined_singleton (i : Fin 3) : joined {i} = atoms i := by
  simp only [joined, FiniteSeedAtomJoinRows.rows, Finset.sup_singleton]
  exact sup_eq_right.mpr (seed_le_atom i)

theorem joined_union (s t : Finset (Fin 3)) : joined s ⊔ joined t = joined (s ∪ t) :=
  FiniteSeedAtomJoinRows.union H atoms s t

theorem join4_5 : rows 4 ⊔ rows 5 = rows 6 := by
  have h := congrArg (fun W : Subgroup Ambient =>
    MulAut.conj S8Seed29NormalizerRoots.normalizer • W) S8Seed29LowJoin5_7.exact_eq
  dsimp -failIfUnchanged only at h
  rw [Subgroup.smul_sup, S8Seed29LowNormalizer5.exact_eq,
    S8Seed29LowConjugacy.conjugates_row7, S8Seed29LowConjugacy.conjugates_row1] at h
  simpa only [sup_comm] using! h

theorem joined_pair01 : joined {0, 1} = rows 6 := by
  have h := joined_union {0} {1}
  rw [Finset.singleton_union, joined_singleton, joined_singleton] at h
  change rows 4 ⊔ rows 5 = joined {0, 1} at h
  exact h.symm.trans join4_5

theorem joined_pair02 : joined {0, 2} = rows 3 := by
  have h := joined_union {0} {2}
  rw [Finset.singleton_union, joined_singleton, joined_singleton] at h
  change rows 4 ⊔ rows 7 = joined {0, 2} at h
  exact h.symm.trans S8Seed29LowJoin4_7.exact_eq

theorem joined_pair12 : joined {1, 2} = rows 1 := by
  have h := joined_union {1} {2}
  rw [Finset.singleton_union, joined_singleton, joined_singleton] at h
  change rows 5 ⊔ rows 7 = joined {1, 2} at h
  exact h.symm.trans S8Seed29LowJoin5_7.exact_eq

theorem joined_triple : joined {0, 1, 2} = rows 2 := by
  have h := joined_union {1, 2} {0}
  have hset : ({1, 2} ∪ {0} : Finset (Fin 3)) = {0, 1, 2} := by decide +kernel
  rw [hset, joined_pair12, joined_singleton] at h
  exact h.symm.trans S8Seed29LowJoin1_4.exact_eq

def atomPermutation : Fin 3 → Fin 3 := ![2, 1, 0]

theorem conjugates_atoms (i : Fin 3) : MulAut.conj S8Seed29NormalizerRoots.normalizer •
    atoms i = atoms (atomPermutation i) := by
  fin_cases i
  · exact S8Seed29LowConjugacy.conjugates_row4
  · exact S8Seed29LowNormalizer5.exact_eq
  · exact S8Seed29LowConjugacy.conjugates_row7

theorem conjugates_joined (s : Finset (Fin 3)) :
    MulAut.conj S8Seed29NormalizerRoots.normalizer • joined s =
      joined (s.image atomPermutation) :=
  FiniteSeedAtomJoinRows.conjugated H atoms S8Seed29NormalizerRoots.normalizer
    atomPermutation S8Seed29NormalizerRoots.normalizes_seed conjugates_atoms s

/-- Every literal low model has an actual finite-atom join description. -/
theorem model_is_joined (i : Fin 8) : ∃ s : Finset (Fin 3), rows i = joined s := by
  fin_cases i
  · exact ⟨∅, joined_empty.symm⟩
  · exact ⟨{1, 2}, joined_pair12.symm⟩
  · exact ⟨{0, 1, 2}, joined_triple.symm⟩
  · exact ⟨{0, 2}, joined_pair02.symm⟩
  · exact ⟨{0}, (joined_singleton 0).symm⟩
  · exact ⟨{1}, (joined_singleton 1).symm⟩
  · exact ⟨{0, 1}, joined_pair01.symm⟩
  · exact ⟨{2}, (joined_singleton 2).symm⟩

private theorem finset_ext_three (s t : Finset (Fin 3))
    (h0 : (0 ∈ s ↔ 0 ∈ t)) (h1 : (1 ∈ s ↔ 1 ∈ t))
    (h2 : (2 ∈ s ↔ 2 ∈ t)) : s = t := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The arbitrary finite joins introduce no additional literal action. -/
theorem joined_is_model (s : Finset (Fin 3)) : ∃ i : Fin 8, joined s = rows i := by
  by_cases h0 : (0 : Fin 3) ∈ s
  · by_cases h1 : (1 : Fin 3) ∈ s
    · by_cases h2 : (2 : Fin 3) ∈ s
      · have hs : s = {0, 1, 2} := finset_ext_three _ _ (by simp [h0])
          (by simp [h1]) (by simp [h2])
        exact ⟨2, (congrArg joined hs).trans joined_triple⟩
      · have hs : s = {0, 1} := finset_ext_three _ _ (by simp [h0])
          (by simp [h1]) (by simp [h2])
        exact ⟨6, (congrArg joined hs).trans joined_pair01⟩
    · by_cases h2 : (2 : Fin 3) ∈ s
      · have hs : s = {0, 2} := finset_ext_three _ _ (by simp [h0])
          (by simp [h1]) (by simp [h2])
        exact ⟨3, (congrArg joined hs).trans joined_pair02⟩
      · have hs : s = {0} := finset_ext_three _ _ (by simp [h0])
          (by simp [h1]) (by simp [h2])
        exact ⟨4, (congrArg joined hs).trans (joined_singleton 0)⟩
  · by_cases h1 : (1 : Fin 3) ∈ s
    · by_cases h2 : (2 : Fin 3) ∈ s
      · have hs : s = {1, 2} := finset_ext_three _ _ (by simp [h0])
          (by simp [h1]) (by simp [h2])
        exact ⟨1, (congrArg joined hs).trans joined_pair12⟩
      · have hs : s = {1} := finset_ext_three _ _ (by simp [h0])
          (by simp [h1]) (by simp [h2])
        exact ⟨5, (congrArg joined hs).trans (joined_singleton 1)⟩
    · by_cases h2 : (2 : Fin 3) ∈ s
      · have hs : s = {2} := finset_ext_three _ _ (by simp [h0])
          (by simp [h1]) (by simp [h2])
        exact ⟨7, (congrArg joined hs).trans (joined_singleton 2)⟩
      · have hs : s = ∅ := finset_ext_three _ _ (by simp [h0])
          (by simp [h1]) (by simp [h2])
        exact ⟨0, (congrArg joined hs).trans joined_empty⟩

end SymmetricSubgroupAsymptotics.S8Seed29AtomRows
end

end
