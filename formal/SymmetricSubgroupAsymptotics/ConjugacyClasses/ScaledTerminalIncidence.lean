module

public import SymmetricSubgroupAsymptotics.Binary.TerminalAttachmentBound

@[expose] public section

/-!
# Terminal record weights with a weight on the relation dimension

The weight of a terminal image is a sum over relation subspaces `B` of `2^{(u+d) dim B}`
(`terminalOriginalImageWeight_record`). We add a factor `2^{k dim B}` to each term
(`terminalScaledMapWeight`). The records with a given relation subspace `B` number at most
`(72 2^τ)^{dim B} 2^{(u+d)(r - 2 dim B)}`, where `τ` is the rank of the inflation kernel
(`terminalCriticalRecordMaps_canonical_count_le`). So the scaled weights of all maps satisfy the
bound of the unscaled ones with `τ + k` in place of `τ` (`terminalScaledWeightedMaps_le`). After
the record divisor, the scaled weights of the ordered records of all ranks are at most
`terminalGaussianDoubleSum r c d (τ + k)` (`sum_terminalScaledOrderedWeight_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics

attribute [local instance] Fintype.ofFinite

local instance {D F : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    [AddCommGroup F] [Module (ZMod 2) F] [Finite D] [Finite F] :
    Finite (D →ₗ[ZMod 2] F) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

variable {ι : Type} [Fintype ι] (a : ℕ) (s : ι → Bool)

/-- The central weight of a record with the factor `2^{k dim B}` on each relation subspace `B`. -/
def terminalScaledMapWeight (u k : ℕ) (T : Type) [Group T]
    (p : ((Fin u → ZMod 2) × BinaryAbelianization T) →ₗ[ZMod 2] CriticalProductSpace a s) : ℝ :=
  ∑ B : Submodule (ZMod 2) (ι → ZMod 2),
    if B ≤ terminalCriticalRecordAnnihilator a s (terminalExteriorMap T) p then
      (2 : ℝ) ^ (k * Module.finrank (ZMod 2) B) *
        (2 : ℝ) ^ ((u + binaryCharacterRank T) * Module.finrank (ZMod 2) B)
    else 0

theorem terminalScaledMapWeight_nonneg (u k : ℕ) (T : Type) [Group T] (p) :
    0 ≤ terminalScaledMapWeight a s u k T p := by
  apply Finset.sum_nonneg
  intro B _
  split_ifs <;> positivity

/-- The scaled weights of all maps onto every nonabelian quotient coordinate. -/
def terminalScaledWeightedMaps (u k : ℕ) (T : Type) [Group T] [Finite T] : ℝ :=
  ∑ p : ((Fin u → ZMod 2) × BinaryAbelianization T) →ₗ[ZMod 2] CriticalProductSpace a s,
    if ∀ i, Function.Surjective (fun x => (p x).2 i) then
      terminalScaledMapWeight a s u k T p else 0

private theorem sum_indicator_card {X : Type*} [Fintype X]
    (P : X → Prop) [DecidablePred P] (z : ℝ) :
    (∑ x, if P x then z else 0) = (Nat.card {x // P x} : ℝ) * z := by
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Interchanging the sums over maps and over relation subspaces. -/
theorem terminalScaledWeightedMaps_eq (u k : ℕ) (T : Type) [Group T] [Finite T] :
    terminalScaledWeightedMaps a s u k T =
      ∑ B : Submodule (ZMod 2) (ι → ZMod 2),
        (Nat.card (TerminalCriticalRecordMaps (U := Fin u → ZMod 2) a s
          (terminalExteriorMap T) B) : ℝ) *
            ((2 : ℝ) ^ (k * Module.finrank (ZMod 2) B) *
              (2 : ℝ) ^ ((u + binaryCharacterRank T) * Module.finrank (ZMod 2) B)) := by
  unfold terminalScaledWeightedMaps terminalScaledMapWeight
  calc
    _ = ∑ p : ((Fin u → ZMod 2) × BinaryAbelianization T) →ₗ[ZMod 2] CriticalProductSpace a s,
        ∑ B : Submodule (ZMod 2) (ι → ZMod 2),
          if (∀ i, Function.Surjective (fun x => (p x).2 i)) ∧
            B ≤ terminalCriticalRecordAnnihilator a s (terminalExteriorMap T) p then
              (2 : ℝ) ^ (k * Module.finrank (ZMod 2) B) *
                (2 : ℝ) ^ ((u + binaryCharacterRank T) * Module.finrank (ZMod 2) B) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      split_ifs with hp
      · simp [hp]
      · simp only [hp, false_and, ite_false, Finset.sum_const_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B _
      simpa only [TerminalCriticalRecordMaps] using sum_indicator_card
        (fun p : ((Fin u → ZMod 2) × BinaryAbelianization T) →ₗ[ZMod 2] CriticalProductSpace a s =>
          (∀ i, Function.Surjective (fun x => (p x).2 i)) ∧
            B ≤ terminalCriticalRecordAnnihilator a s (terminalExteriorMap T) p)
        ((2 : ℝ) ^ (k * Module.finrank (ZMod 2) B) *
          (2 : ℝ) ^ ((u + binaryCharacterRank T) * Module.finrank (ZMod 2) B))

/-- The bound of `terminalCriticalWeightedMaps_le` with `τ + k` in place of `τ`. -/
theorem terminalScaledWeightedMaps_le (u k : ℕ) (T : Type) [Group T] [Finite T] :
    terminalScaledWeightedMaps a s u k T ≤
      ∑ l ∈ Finset.range (Fintype.card ι + 1), (binaryGaussianCoefficient (Fintype.card ι) l : ℝ) *
        ((72 : ℝ) * 2 ^ (Module.finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k)) ^ l *
          2 ^ ((u + binaryCharacterRank T) * (criticalProductRank a s - 2 * l)) *
            2 ^ ((u + binaryCharacterRank T) * l) := by
  rw [terminalScaledWeightedMaps_eq]
  calc
    _ ≤ ∑ B : Submodule (ZMod 2) (ι → ZMod 2),
        ((72 : ℝ) * 2 ^ (Module.finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k)) ^
          Module.finrank (ZMod 2) B *
        2 ^ ((u + binaryCharacterRank T) * (criticalProductRank a s - 2 * Module.finrank (ZMod 2) B)) *
          2 ^ ((u + binaryCharacterRank T) * Module.finrank (ZMod 2) B) := by
      apply Finset.sum_le_sum
      intro B _
      have h := terminalCriticalRecordMaps_canonical_count_le (U := Fin u → ZMod 2) (T := T) a s B
      simp only [Module.finrank_pi, Fintype.card_fin] at h
      have h' : (Nat.card (TerminalCriticalRecordMaps (U := Fin u → ZMod 2) a s
          (terminalExteriorMap T) B) : ℝ) ≤
          ((72 : ℝ) * 2 ^ Module.finrank (ZMod 2) (terminalRestrictedInflationKernel T)) ^
            Module.finrank (ZMod 2) B *
          2 ^ ((u + binaryCharacterRank T) *
            (criticalProductRank a s - 2 * Module.finrank (ZMod 2) B)) := by
        exact_mod_cast h
      have e : ((72 : ℝ) * 2 ^ (Module.finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k)) ^
            Module.finrank (ZMod 2) B =
          ((72 : ℝ) * 2 ^ Module.finrank (ZMod 2) (terminalRestrictedInflationKernel T)) ^
            Module.finrank (ZMod 2) B * (2 : ℝ) ^ (k * Module.finrank (ZMod 2) B) := by
        rw [pow_mul, ← mul_pow, pow_add, mul_assoc]
      rw [e]
      calc
        _ ≤ (((72 : ℝ) * 2 ^ Module.finrank (ZMod 2) (terminalRestrictedInflationKernel T)) ^
              Module.finrank (ZMod 2) B *
            2 ^ ((u + binaryCharacterRank T) *
              (criticalProductRank a s - 2 * Module.finrank (ZMod 2) B))) *
            ((2 : ℝ) ^ (k * Module.finrank (ZMod 2) B) *
              (2 : ℝ) ^ ((u + binaryCharacterRank T) * Module.finrank (ZMod 2) B)) :=
          mul_le_mul_of_nonneg_right h' (by positivity)
        _ = _ := by ring
    _ = _ := by
      rw [binary_subspace_sum_by_rank]
      simp only [Module.finrank_pi]
      apply Finset.sum_congr rfl
      intro l hl
      have hr (B : {B : Submodule (ZMod 2) (ι → ZMod 2) // Module.finrank (ZMod 2) B = l}) :
          Module.finrank (ZMod 2) B.1 = l := B.2
      simp only [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
      rw [binary_subspace_rank_card (V := ι → ZMod 2) l (by simpa using hl)]
      simp only [Module.finrank_pi, Nat.card_eq_fintype_card]
      ring

/-- The scaled weight of an ordered record, read through the physical quotient basis. -/
def terminalScaledOrderedWeight (u k : ℕ) (T : Type) [Group T]
    (p : ((Fin u → ZMod 2) × BinaryAbelianization T) →ₗ[ZMod 2]
      (Fin (criticalProductRank a s) → ZMod 2)) : ℝ :=
  if ∀ i, Function.Surjective (fun x => (terminalRecordPhysicalMap a s u T p x).2 i) then
    terminalScaledMapWeight a s u k T (terminalRecordPhysicalMap a s u T p) else 0

theorem terminalScaledOrderedWeight_eq (u k : ℕ) (T : Type) [Group T]
    (p : ((Fin u → ZMod 2) × BinaryAbelianization T) →ₗ[ZMod 2]
      (Fin (criticalProductRank a s) → ZMod 2)) :
    terminalScaledOrderedWeight a s u k T p =
      if ∀ i, Function.Surjective (fun x => (terminalRecordPhysicalMap a s u T p x).2 i) then
        terminalScaledMapWeight a s u k T (terminalRecordPhysicalMap a s u T p) else 0 := rfl

theorem terminalScaledOrderedWeight_nonneg (u k : ℕ) (T : Type) [Group T] (p) :
    0 ≤ terminalScaledOrderedWeight a s u k T p := by
  unfold terminalScaledOrderedWeight
  split_ifs
  · exact terminalScaledMapWeight_nonneg a s u k T _
  · exact le_rfl

/-- Dropping vertical injectivity and changing the quotient basis, as for the unscaled weights
(`terminalOriginalOrderedWeight_le`). -/
theorem terminalScaledOrderedWeight_sum_le (u k : ℕ) (T : Type) [Group T] [Finite T] :
    (∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
        (V := Fin (criticalProductRank a s) → ZMod 2) u,
      terminalScaledOrderedWeight a s u k T p.1) ≤
      terminalScaledWeightedMaps a s u k T := by
  let w := terminalScaledOrderedWeight a s u k T
  have hw (p) : 0 ≤ w p := terminalScaledOrderedWeight_nonneg a s u k T p
  calc
    _ ≤ ∑ p : ((Fin u → ZMod 2) × BinaryAbelianization T) →ₗ[ZMod 2]
        (Fin (criticalProductRank a s) → ZMod 2), w p := by
      have h := Fintype.sum_subtype_add_sum_subtype
        (fun p : ((Fin u → ZMod 2) × BinaryAbelianization T) →ₗ[ZMod 2]
          (Fin (criticalProductRank a s) → ZMod 2) =>
          Function.Injective (p.comp (LinearMap.inl _ _ _))) w
      have hn : 0 ≤ ∑ p : {p : ((Fin u → ZMod 2) × BinaryAbelianization T) →ₗ[ZMod 2]
          (Fin (criticalProductRank a s) → ZMod 2) //
          ¬ Function.Injective (p.comp (LinearMap.inl _ _ _))}, w p.1 :=
        Finset.sum_nonneg (fun p _ => hw p.1)
      exact (le_add_of_nonneg_right hn).trans h.le
    _ = _ := by
      exact Fintype.sum_equiv
        (LinearEquiv.congrRight (criticalProductChart a s)).toEquiv _ _
        (fun p => by
          show terminalScaledOrderedWeight a s u k T p = _
          rw [terminalScaledOrderedWeight_eq]
          split_ifs
          · rfl
          · next h h' => exact absurd h h'
          · next h h' => exact absurd h' h
          · rfl)

/-- The scaled weights of the ordered records of every rank, divided by the record divisor, are
at most the terminal double sum with `τ + k` in place of `τ`. -/
theorem sum_terminalScaledOrderedWeight_le (k : ℕ) (T : Type) [Group T] [Finite T] :
    (∑ u ∈ Finset.range (criticalProductRank a s + 1),
      (∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
          (V := Fin (criticalProductRank a s) → ZMod 2) u,
        terminalScaledOrderedWeight a s u k T p.1) /
        (terminalRecordDivisor u (binaryCharacterRank T) : ℝ)) ≤
      terminalGaussianDoubleSum (criticalProductRank a s) (Fintype.card ι)
        (binaryCharacterRank T)
        (Module.finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) := by
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    (terminalRecordIncidenceSum_le _ _ _ _ (terminalCritical_two_card_le_rank a s))
  have hd : (0 : ℝ) ≤ (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by positivity
  have h := div_le_div_of_nonneg_right
    ((terminalScaledOrderedWeight_sum_le a s u k T).trans
      (terminalScaledWeightedMaps_le a s u k T)) hd
  simpa only [terminalRecordIncidenceTerm, Finset.sum_div] using h

end SymmetricSubgroupAsymptotics
