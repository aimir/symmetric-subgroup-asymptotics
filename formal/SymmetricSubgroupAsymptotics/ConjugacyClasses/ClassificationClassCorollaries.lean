import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassificationClassAsymptotic
import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassFractions

/-!
# Random conjugacy classes of subgroups, from the classification

The class form of T1 (`ClassT1`) follows from the classification of finite simple groups
(`AxiomCFSGConditional.classT1_of_cfsg`). So do its consequences for a subgroup in a random
conjugacy class of subgroups of `S_n`: all but an `O(2^{-cn})` fraction of the classes consist of
critical subgroups, of subgroups with all orbits of length at most 8, of 2-groups for even `n`, of
2-groups or groups with a nilpotent normal subgroup of index 2, and of 2-groups or semidirect
products `A ⋊ P` in which an element of the 2-group `P` inverts the normal subgroup `A` of
order 3.

The bounds from `ClassT1` count the classes that contain a subgroup failing the property
(`familyClasses`). The statements from the classification count the classes `q` whose
representative `q.out` fails it, as many when the property is closed under conjugation
(`card_out_eq_card_familyClasses`), and write `subgroupConjClassCount n` for the number of
classes.
-/

set_option autoImplicit false

noncomputable section

namespace SymmetricSubgroupAsymptotics

/-- The class form of T1, from the bundled inputs. -/
theorem classT1_of_inputs (I : OrderMoments.PreE7Inputs) : ClassT1 :=
  subgroupClassCount_asymptotic_of_inputs I

/-- The classes whose representative has a property are among the classes that meet it. -/
theorem card_out_le_card_familyClasses (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)) → Prop) :
    Nat.card {q : SubgroupConjClasses (Fin n) // P q.out} ≤ Nat.card (familyClasses P) := by
  have hsub : {q : SubgroupConjClasses (Fin n) | P q.out} ⊆ familyClasses P :=
    fun q hq ↦ ⟨q.out, hq, Quotient.out_eq q⟩
  exact Nat.card_mono (Set.toFinite _) hsub

/-- A bound on the classes that meet a property bounds the classes whose representative has it. -/
theorem card_out_le_of_card_familyClasses_le {n : ℕ} {P : Subgroup (Equiv.Perm (Fin n)) → Prop}
    {b : ℝ} (h : (Nat.card (familyClasses P) : ℝ) ≤ b) :
    (Nat.card {q : SubgroupConjClasses (Fin n) // P q.out} : ℝ) ≤ b :=
  le_trans (by exact_mod_cast card_out_le_card_familyClasses n P) h

/-- For a property closed under conjugation, the classes whose representative has it are the
classes that meet it. -/
theorem card_out_eq_card_familyClasses (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hP : ∀ (σ : Equiv.Perm (Fin n)) H, P H → P (relabelSubgroup σ H)) :
    Nat.card {q : SubgroupConjClasses (Fin n) // P q.out} = Nat.card (familyClasses P) := by
  have hset : {q : SubgroupConjClasses (Fin n) | P q.out} = familyClasses P := by
    ext q
    constructor
    · intro hq
      exact ⟨q.out, hq, Quotient.out_eq q⟩
    · rintro ⟨H, hH, rfl⟩
      have h : subgroupConjClass (subgroupConjClass H).out = subgroupConjClass H :=
        Quotient.out_eq _
      obtain ⟨σ, hσ⟩ := (subgroupConjClass_eq_iff _ _).mp h
      show P (subgroupConjClass H).out
      rw [← hσ]
      exact hP σ H hH
  rw [← hset]
  rfl

end SymmetricSubgroupAsymptotics

namespace SymmetricSubgroupAsymptotics.AxiomCFSGConditional

/-- The class form of T1, from the classification of finite simple groups. -/
theorem classT1_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) : ClassT1 := by
  obtain ⟨I⟩ := nonempty_preE7Inputs_of_cfsg hCFSG
  exact classT1_of_inputs I

/-- All but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
critical subgroups, from the classification of finite simple groups. -/
theorem noncriticalClassCount_le_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {q : SubgroupConjClasses (Fin n) // ¬ IsCriticalSubgroup n q.out} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ := noncriticalClassCount_le_of_classT1 (classT1_of_cfsg hCFSG)
  exact ⟨c, K, hc, hK, N, fun n hn ↦ (card_out_le_of_card_familyClasses_le (h n hn) :)⟩

/-- All but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
subgroups with all orbits of length at most 8, from the classification of finite simple
groups. -/
theorem classCount_orbit_gt_eight_le_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {q : SubgroupConjClasses (Fin n) //
          ∃ x : Fin n, 8 < (MulAction.orbit q.out x).ncard} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ :=
    classCount_orbit_gt_eight_le_of_classT1 (classT1_of_cfsg hCFSG)
  exact ⟨c, K, hc, hK, N, fun n hn ↦ (card_out_le_of_card_familyClasses_le (h n hn) :)⟩

/-- For even `n`, all but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n`
consist of 2-groups, from the classification of finite simple groups. -/
theorem classCount_not_isPGroup_two_le_of_cfsg (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Nat.card {q : SubgroupConjClasses (Fin n) // ¬ IsPGroup 2 q.out} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ :=
    classCount_not_isPGroup_two_le_of_classT1 (classT1_of_cfsg hCFSG)
  exact ⟨c, K, hc, hK, N, fun n hn he ↦ (card_out_le_of_card_familyClasses_le (h n hn he) :)⟩

/-- All but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
2-groups or of groups with a nilpotent normal subgroup of index 2, from the classification of
finite simple groups. -/
theorem classCount_not_isPGroup_two_or_nilpotent_le_of_cfsg
    (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {q : SubgroupConjClasses (Fin n) // ¬ (IsPGroup 2 q.out ∨
          ∃ M : Subgroup q.out, M.Normal ∧ M.index = 2 ∧ Group.IsNilpotent M)} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ :=
    classCount_not_isPGroup_two_or_nilpotent_le_of_classT1 (classT1_of_cfsg hCFSG)
  exact ⟨c, K, hc, hK, N, fun n hn ↦ (card_out_le_of_card_familyClasses_le (h n hn) :)⟩

/-- All but an `O(2^{-cn})` fraction of the conjugacy classes of subgroups of `S_n` consist of
2-groups or of semidirect products `A ⋊ P` of a normal subgroup `A` of order 3 and a 2-group `P`,
in which some element of `P` inverts `A`, from the classification of finite simple groups. -/
theorem classCount_not_isPGroup_two_or_isInversionSemidirect_le_of_cfsg
    (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {q : SubgroupConjClasses (Fin n) // ¬ (IsPGroup 2 q.out ∨
          ∃ A P : Subgroup q.out, A.Normal ∧ Nat.card A = 3 ∧ IsPGroup 2 P ∧ A.IsComplement' P ∧
            ∃ p ∈ P, ∀ a ∈ A, p * a * p⁻¹ = a⁻¹)} : ℝ) ≤
        K * (2 : ℝ) ^ (-c * (n : ℝ)) * subgroupConjClassCount n := by
  obtain ⟨c, K, hc, hK, N, h⟩ :=
    classCount_not_isPGroup_two_or_isInversionSemidirect_le_of_classT1 (classT1_of_cfsg hCFSG)
  exact ⟨c, K, hc, hK, N, fun n hn ↦ (card_out_le_of_card_familyClasses_le (h n hn) :)⟩

end SymmetricSubgroupAsymptotics.AxiomCFSGConditional
