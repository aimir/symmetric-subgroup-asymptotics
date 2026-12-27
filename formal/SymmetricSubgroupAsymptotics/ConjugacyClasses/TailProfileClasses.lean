module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.TailCriticalOrbits
public import SymmetricSubgroupAsymptotics.Binary.BinaryTerminalFullTailCount

@[expose] public section

/-!
# Classes of a mixed profile with a small tail

Let `p` be a critical profile of rank `R` with `c` nonabelian occurrences, and let a tail of
half-support `C` be fixed. Every tail subgroup `T` is assumed to carry the two marks:
binary character rank `d + 1 ≤ C` and H² mark `τ ≤ C`. Let `(24 R)^{256} ≤ 2^k`.

Over one tail subgroup `T`, the symmetries with identity linear map fix every actual subgroup,
and the others fix few (`sum_tailInvariant_le`). Both parts are at most the number of symmetries
with identity linear map times `tailProfileBound R c C k`, which is
`3 A W + 2 B`, where `A` is the Hall prefactor at `C + k`, `W` the terminal Gaussian weight of
`R` and `C - 1`, and `B` the rigidity constant below `R + C` (`tailFibre_le`).

So the classes of the mixed profile are at most the class weight of `p` times the number of tail
subgroups times `tailProfileBound R c C k` (`tailProfileOrbits_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics

open MulAction Module BinaryCarrierWord BinaryCarrierOccurrenceWord BinaryCarrierMixedProfile

attribute [local instance] Fintype.ofFinite

/-! ### The constants -/

/-- The rigidity constant of every dimension below `n`: `2 B 2^{(n-1)^2/4}/φ`. -/
def tailRigidityBound (n : ℕ) : ℝ :=
  2 * eulerProduct⁻¹ * rigidityBase n * (2 : ℝ) ^ (((n : ℝ) - 1) ^ 2 / 4)

theorem tailRigidityBound_nonneg (n : ℕ) : 0 ≤ tailRigidityBound n := by
  have hφ := euler_positive
  have hB : 0 ≤ rigidityBase n := le_trans zero_le_one (one_le_rigidityBase n)
  have h3 : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr hφ.le
  unfold tailRigidityBound
  positivity

theorem rigidityBase_mono {D n : ℕ} (h : D ≤ n) : rigidityBase D ≤ rigidityBase n := by
  have hφ : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  have h' : (D : ℝ) ≤ n := by exact_mod_cast h
  unfold rigidityBase
  apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The rigidity constant of a dimension below `n` is at most the rigidity bound of `n`. -/
theorem tailRigidityConstant_le {D n : ℕ} (hD : D + 1 ≤ n)
    (ht : rigidityBase D * (2 : ℝ) ^ (-(D : ℝ) / 16) ≤ 1) :
    tailRigidityConstant D ≤ tailRigidityBound n := by
  have hφ : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  have hB : 0 ≤ rigidityBase D := le_trans zero_le_one (one_le_rigidityBase D)
  have ht0 : 0 ≤ rigidityBase D * (2 : ℝ) ^ (-(D : ℝ) / 16) :=
    mul_nonneg hB (Real.rpow_nonneg (by norm_num) _)
  have hsqrt : (rigidityBase D * (2 : ℝ) ^ (-(D : ℝ) / 16)) ^ ((1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one ht0 ht (by norm_num)
  have hDn : (D : ℝ) ≤ (n : ℝ) - 1 := by
    have : ((D + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hD
    push_cast at this
    linarith
  have hexp : (D : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - 1) ^ 2 / 4 := by
    have h0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have := pow_le_pow_left₀ h0 hDn 2
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hBn := rigidityBase_mono (show D ≤ n by omega)
  have hBn0 : 0 ≤ 2 * eulerProduct⁻¹ * rigidityBase n * 1 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hφ)
      (le_trans zero_le_one (one_le_rigidityBase n))) zero_le_one
  unfold tailRigidityConstant tailRigidityBound
  calc
    _ ≤ 2 * eulerProduct⁻¹ * rigidityBase D * 1 * (2 : ℝ) ^ ((D : ℝ) ^ 2 / 4) := by
      gcongr
    _ ≤ 2 * eulerProduct⁻¹ * rigidityBase n * 1 * (2 : ℝ) ^ (((n : ℝ) - 1) ^ 2 / 4) := by
      gcongr
    _ = _ := by ring

theorem prefactor_mono_support (R c C k : ℕ) :
    BinaryTerminalFullTailCount.prefactor R c C ≤
      BinaryTerminalFullTailCount.prefactor R c (C + k) := by
  unfold BinaryTerminalFullTailCount.prefactor
  have hφ : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
  have hexp : ((C : ℝ) + 7) ^ 2 / 3 ≤ (((C + k : ℕ) : ℝ) + 7) ^ 2 / 3 := by
    push_cast
    have h0 : (0 : ℝ) ≤ (C : ℝ) + 7 := by positivity
    have h1 : (C : ℝ) + 7 ≤ (C : ℝ) + k + 7 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have := pow_le_pow_left₀ h0 h1 2
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  gcongr

/-- `3 A W + 2 B`: the Hall prefactor `A` at `C + k`, the terminal Gaussian weight `W` of `R` and
`C - 1`, and the rigidity bound `B` of `R + C`. -/
def tailProfileBound (R c C k : ℕ) : ℝ :=
  3 * BinaryTerminalFullTailCount.prefactor R c (C + k) * terminalGaussianWeight R (C - 1) +
    2 * tailRigidityBound (R + C)

theorem tailProfileBound_nonneg (R c C k : ℕ) : 0 ≤ tailProfileBound R c C k := by
  have h1 := BinaryTerminalFullTailCount.prefactor_nonneg R c (C + k)
  have h2 := (terminalGaussianWeight_pos R (C - 1)).le
  have h3 := tailRigidityBound_nonneg (R + C)
  unfold tailProfileBound
  positivity

/-! ### One tail subgroup -/

section Fibre

variable (p : CriticalProfile) (T : Type) [Group T] [Finite T]

/-- The actual subgroups over a marked tail, counted with their stabilizers in the critical
symmetries, are at most the symmetries with identity linear map times `tailProfileBound`. -/
theorem tailFibre_le (k C : ℕ) (hR : 2 ≤ p.rank)
    (ht : ∀ D : ℕ, p.rank ≤ D → rigidityBase D * (2 : ℝ) ^ (-(D : ℝ) / 16) ≤ 1)
    (hsmall : ∀ D : ℕ, p.rank ≤ D → (p.rank : ℝ) * 12 * largeRelationBase D ≤ 1 / 2)
    (hk : ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ k)
    (hd : binaryCharacterRank T + 1 ≤ C)
    (hτ : finrank (ZMod 2) (terminalRestrictedInflationKernel T) ≤ C) :
    ∑ c : CriticalCoordinates p,
      (Nat.card {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T //
        TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) T
          (tailSymmetryMap p c) J.1} : ℝ) ≤
      (Nat.card {c : CriticalCoordinates p //
          profileLinear criticalBinaryQuotients c = LinearMap.id} : ℝ) *
        tailProfileBound p.rank (Fintype.card (CriticalProfileNonabelianIndex p)) C k := by
  set R := p.rank
  set c := Fintype.card (CriticalProfileNonabelianIndex p)
  set d := binaryCharacterRank T
  set τ := finrank (ZMod 2) (terminalRestrictedInflationKernel T)
  set A := BinaryTerminalFullTailCount.prefactor R c (C + k)
  set W := terminalGaussianWeight R (C - 1)
  set I := (Nat.card {c : CriticalCoordinates p //
    profileLinear criticalBinaryQuotients c = LinearMap.id} : ℝ)
  have hA : 0 ≤ A := BinaryTerminalFullTailCount.prefactor_nonneg R c (C + k)
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hc : 2 * c ≤ R := by
    have h := terminalCritical_two_card_le_rank p.abelianRank (criticalProfileNonabelianChoice p)
    rwa [criticalProfile_product_rank] at h
  have hdC : d ≤ C - 1 := by omega
  have hW : terminalGaussianWeight R d ≤ W := terminalGaussianWeight_mono_right R hdC
  have hKL : (∏ x : ProfileOccurrence p.multiplicity,
      (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) = I := by
    show _ = ((Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
      criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} : ℕ) : ℝ)
    rw [card_identityCoordinates]
    push_cast
    exact Finset.prod_congr rfl fun x _ ↦ by rw [criticalLocalKernel_card]
  -- the actual subgroups over `T`
  have hact : (Nat.card (TerminalActualSubgroups p.abelianRank
      (criticalProfileNonabelianChoice p) T) : ℝ) ≤ A * W := by
    have h1 := terminalActualSubgroups_card_le_doubleSum p.abelianRank
      (criticalProfileNonabelianChoice p) T
    rw [criticalProfile_product_rank] at h1
    have h2 := terminalGaussianDoubleSum_hall_le R c d τ C hc hτ
    have h3 := prefactor_mono_support R c C k
    calc
      _ ≤ _ := h1
      _ ≤ _ := h2
      _ = BinaryTerminalFullTailCount.prefactor R c C * terminalGaussianWeight R d := by
        unfold BinaryTerminalFullTailCount.prefactor
        ring
      _ ≤ A * W := mul_le_mul h3 hW (terminalGaussianWeight_pos R d).le hA
  -- the double sum with `τ + k`
  have hds : terminalGaussianDoubleSum R c d (τ + k) ≤ A * W := by
    have h2 := terminalGaussianDoubleSum_hall_le R c d (τ + k) (C + k) hc (by omega)
    calc
      _ ≤ _ := h2
      _ = A * terminalGaussianWeight R d := by
        unfold A BinaryTerminalFullTailCount.prefactor
        ring
      _ ≤ A * W := mul_le_mul_of_nonneg_left hW hA
  have hrig : tailRigidityConstant (R + d) ≤ tailRigidityBound (R + C) :=
    tailRigidityConstant_le (by omega) (ht (R + d) (Nat.le_add_right R d))
  -- the symmetries with nonidentity linear map
  have hne := sum_tailInvariant_le p T k hR (ht (R + d) (Nat.le_add_right R d))
    (hsmall (R + d) (Nat.le_add_right R d)) hk
  rw [hKL] at hne
  -- split the symmetries
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun c : CriticalCoordinates p ↦ profileLinear criticalBinaryQuotients c = LinearMap.id)]
  have hid : ∑ c : {c : CriticalCoordinates p //
        profileLinear criticalBinaryQuotients c = LinearMap.id},
      (Nat.card {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T //
        TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) T
          (tailSymmetryMap p c.1) J.1} : ℝ) ≤ I * (A * W) := by
    calc
      _ ≤ ∑ _c : {c : CriticalCoordinates p //
            profileLinear criticalBinaryQuotients c = LinearMap.id},
          (Nat.card (TerminalActualSubgroups p.abelianRank
            (criticalProfileNonabelianChoice p) T) : ℝ) := by
        apply Finset.sum_le_sum
        intro c _
        exact_mod_cast Finite.card_subtype_le _
      _ = I * (Nat.card (TerminalActualSubgroups p.abelianRank
            (criticalProfileNonabelianChoice p) T) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
      _ ≤ I * (A * W) := mul_le_mul_of_nonneg_left hact hI
  have hne' : ∑ c : {c : CriticalCoordinates p //
        ¬ profileLinear criticalBinaryQuotients c = LinearMap.id},
      (Nat.card {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p) T //
        TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) T
          (tailSymmetryMap p c.1) J.1} : ℝ) ≤
      2 * I * (tailRigidityBound (R + C) + A * W) :=
    hne.trans (mul_le_mul_of_nonneg_left (add_le_add hrig hds) (by positivity))
  calc
    _ ≤ I * (A * W) + 2 * I * (tailRigidityBound (R + C) + A * W) := add_le_add hid hne'
    _ = I * tailProfileBound R c C k := by
      unfold tailProfileBound
      ring

end Fibre

/-! ### The classes of a mixed profile -/

section Profile

variable {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
  (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) (p : CriticalProfile) (m : ι → ℕ)
  (hU : ∀ i, IsPGroup 2 (U i)) {L : ℕ} (occurrences : Fin L ≃ (Σ i, Fin (m i)))
  {P : Subgroup (Equiv.Perm (ModelPoints Ω p m)) → Prop}

/-- The classes of a mixed profile whose tail subgroups carry the two marks are at most the
class weight of `p` times the number of tail subgroups times `tailProfileBound R c C k`. -/
theorem tailProfileOrbits_le
    (hnatural : OrbitProfileFamilyNatural (points Ω) (multiplicity p m) (action Ω U)
      (fun K ↦ OrbitProfileFull (action Ω U) 1 K ∧ P K))
    (k C : ℕ) (hR : 2 ≤ p.rank)
    (ht : ∀ D : ℕ, p.rank ≤ D → rigidityBase D * (2 : ℝ) ^ (-(D : ℝ) / 16) ≤ 1)
    (hsmall : ∀ D : ℕ, p.rank ≤ D → (p.rank : ℝ) * 12 * largeRelationBase D ≤ 1 / 2)
    (hk : ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ k)
    (hmarks : ∀ H : Family (occurrenceWord (localFactor Ω U hU) m occurrences),
      binaryCharacterRank H.1 + 1 ≤ C ∧
        finrank (ZMod 2) (terminalRestrictedInflationKernel H.1) ≤ C) :
    (Nat.card (@orbitRel.Quotient (MixedSymmetries Ω U p m) (ModelFamily Ω U p m P) _
        (orbitProfileSymmetriesAction hnatural)) : ℝ) ≤
      (p.classWeight : ℝ) *
        Nat.card (Family (occurrenceWord (localFactor Ω U hU) m occurrences)) *
          tailProfileBound p.rank (Fintype.card (CriticalProfileNonabelianIndex p)) C k := by
  set X := tailProfileBound p.rank (Fintype.card (CriticalProfileNonabelianIndex p)) C k
  set I := (Nat.card {c : CriticalCoordinates p //
    profileLinear criticalBinaryQuotients c = LinearMap.id} : ℝ)
  set F := (Nat.card (Family (occurrenceWord (localFactor Ω U hU) m occurrences)) : ℝ)
  have hB := mixedOrbits_mul_le Ω U p m hU occurrences hnatural
  rw [Finset.sum_comm] at hB
  have hfib : ∑ H : Family (occurrenceWord (localFactor Ω U hU) m occurrences),
      ∑ c : CriticalCoordinates p,
        (Nat.card {J : TerminalActualSubgroups p.abelianRank (criticalProfileNonabelianChoice p)
            H.1 //
          TailInvariant p.abelianRank (criticalProfileNonabelianChoice p) H.1
            (tailSymmetryMap p c) J.1} : ℝ) ≤ F * (I * X) := by
    calc
      _ ≤ ∑ _H : Family (occurrenceWord (localFactor Ω U hU) m occurrences), I * X :=
        Finset.sum_le_sum fun H _ ↦
          tailFibre_le p H.1 k C hR ht hsmall hk (hmarks H).1 (hmarks H).2
      _ = F * (I * X) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  have hN : (0 : ℝ) < Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
      criticalActionSubgroup) := by
    exact_mod_cast Nat.card_pos
  have hcard : (Nat.card (CriticalCoordinates p) : ℝ) =
      Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
        criticalActionSubgroup) := by
    exact_mod_cast Nat.card_congr (orbitProfileSymmetriesEquiv criticalActionPoints
      p.multiplicity criticalActionSubgroup)
  have hw : (p.classWeight : ℝ) = I / Nat.card (orbitProfileSymmetries criticalActionPoints
      p.multiplicity criticalActionSubgroup) := by
    rw [← identityCoordinates_div_card p, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rw [hcard] at hB
  rw [hw, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hN]
  refine (hB.trans hfib).trans (le_of_eq ?_)
  ring

end Profile

end SymmetricSubgroupAsymptotics
