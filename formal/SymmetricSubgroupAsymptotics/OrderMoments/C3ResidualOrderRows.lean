module

public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderWidth
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderForwardAlgebra
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3PhysicalFrontier

@[expose] public section

/-!
# The regular C3 residual rows weighted by order

The weighted forms of the direct-axis and trivial-low regular C3 rows. A subgroup of
`C3 × S_b` has order at most three times the order of its complement image. In the direct
branch the complement image determines the subgroup. In the trivial-low branch each
complement `K` carries at most `2^{6b/25}` subgroups. So both branches are bounded by `3^s`
times the order moment of `S_b`, with the same pointing factor as the unweighted rows.
When the high branch is empty, the accepted family has a contracting weighted forward row.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open OrderFrontierClosure

/-- A subgroup of `C3 × S_b` has order at most three times that of its complement image. -/
theorem c3_card_pow_le (b : ℕ) (H : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)))
    (s : ℕ) :
    (Nat.card H : ℝ) ^ s ≤ 3 ^ s *
      (Nat.card (H.map (MonoidHom.snd ternaryRegularAction (Equiv.Perm (Fin b)))) : ℝ) ^ s := by
  have h := card_le_card_mul_card_map_snd H
  rw [ternaryRegularAction_card] at h
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) s

theorem finsum_const_eq {α : Type*} [Finite α] (c : ℝ) : ∑ᶠ _ : α, c = Nat.card α * c := by
  letI := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

/-- Weighted pointing for the regular C3 action, whose normalizer has order six. -/
theorem c3_pointing_orderSum_le (b : ℕ)
    (Q : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (hQ : FusionOrbitNatural ternaryRegularAction Q) (s : ℕ) :
    familyOrderSum s (FusionOrbitFamily ternaryRegularAction Q) ≤
      ((b + 3).factorial : ℝ) / (6 * b.factorial) *
        ∑ᶠ H : {H // Q H}, (Nat.card H.1 : ℝ) ^ s := by
  have h := fusionOrbitFamily_orderSum_le ternaryRegularAction Q hQ s
  rw [ternaryRegularAction_normalizer_card] at h
  simp only [TernaryCyclic, Fintype.card_multiplicative, ZMod.card, Fintype.card_fin,
    Nat.cast_ofNat] at h
  unfold familyOrderSum
  refine h.trans_eq ?_
  rw [Nat.add_comm 3 b]
  ring

/-! ### The direct axis -/

theorem c3DirectAxis_local_orderSum_le (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop) (s : ℕ) :
    ∑ᶠ H : {H // C3DirectAxisPredicate b P H}, (Nat.card H.1 : ℝ) ^ s ≤
      3 ^ s * orderMoment s b := by
  let f : {H // C3DirectAxisPredicate b P H} → Subgroup (Equiv.Perm (Fin b)) :=
    fun H => H.1.map (MonoidHom.snd ternaryRegularAction (Equiv.Perm (Fin b)))
  have hf : Function.Injective f := by
    intro H K h
    have h' : c3DirectAxisComplement P (c3DirectAxisPredicateEquiv b P H) =
        c3DirectAxisComplement P (c3DirectAxisPredicateEquiv b P K) := h
    exact (c3DirectAxisPredicateEquiv b P).injective (c3DirectAxisComplement_injective P h')
  calc
    _ ≤ ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), 3 ^ s * (Nat.card J : ℝ) ^ s :=
      finsum_le_of_injective hf (fun J => by positivity) (fun H => c3_card_pow_le b H.1 s)
    _ = _ := by rw [orderMoment, mul_finsum]

theorem c3DirectAxis_physical_orderSum_le (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural ternaryRegularAction P) (s : ℕ) :
    familyOrderSum s (FusionOrbitFamily ternaryRegularAction (C3DirectAxisPredicate b P)) ≤
      ((b + 3).factorial : ℝ) / (6 * b.factorial) * (3 ^ s * orderMoment s b) :=
  (c3_pointing_orderSum_le b _ (c3DirectAxisPredicate_natural b P hP) s).trans
    (mul_le_mul_of_nonneg_left (c3DirectAxis_local_orderSum_le b P s) (by positivity))

/-! ### The trivial low axis -/

theorem c3TrivialLow_character_fibre_card_le (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (K : Subgroup (Equiv.Perm (Fin b))) :
    (Nat.card {χ : {χ : PrimeCharacters 3 K // χ ≠ 0} //
      C3TrivialLowSurvival b P (c3PhysicalCharacterGraph K χ.1)} : ℝ) ≤
        (2 : ℝ) ^ ((6 : ℝ) / 25 * b) := by
  let F := {χ : {χ : PrimeCharacters 3 K // χ ≠ 0} //
    C3TrivialLowSurvival b P (c3PhysicalCharacterGraph K χ.1)}
  by_cases hF : Nonempty F
  · let χ : F := Classical.choice hF
    have hrank : 20 * ternaryCharacterRank K ≤ 3 * b := by
      have h := χ.2.2
      rw [c3PhysicalCharacterGraph_complement] at h
      exact h
    have hcard : Nat.card F ≤ Nat.card (PrimeCharacters 3 K) :=
      Nat.card_le_card_of_injective (fun χ : F => χ.1.1) (by
        intro χ ψ h
        exact Subtype.ext (Subtype.ext h))
    have hchars : Nat.card (PrimeCharacters 3 K) = 3 ^ ternaryCharacterRank K := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 3)
        (V := PrimeCharacters 3 K)]
      simp only [Nat.card_zmod, ternaryCharacterRank]
    calc
      (Nat.card F : ℝ) ≤ (Nat.card (PrimeCharacters 3 K) : ℝ) := by
        exact_mod_cast hcard
      _ = (3 : ℝ) ^ ternaryCharacterRank K := by rw [hchars]; norm_num
      _ ≤ _ := c1_low_power_le b (ternaryCharacterRank K) hrank
  · letI : IsEmpty F := ⟨fun χ => hF ⟨χ⟩⟩
    rw [Nat.card_eq_zero.mpr (Or.inl inferInstance), Nat.cast_zero]
    positivity

/-- The equivalence of the trivial-low branch with its character data. -/
def c3TrivialLowDataEquiv (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop) :
    {H // C3TrivialLowPredicate b P H} ≃ C3TrivialCharacterData b (C3TrivialLowSurvival b P) :=
  (c3TrivialLowPredicateEquiv b P).trans (c3TrivialAxisCharacterEquiv b (C3TrivialLowSurvival b P))

theorem c3TrivialLowDataEquiv_symm_complement (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (d : C3TrivialCharacterData b (C3TrivialLowSurvival b P)) :
    ((c3TrivialLowDataEquiv b P).symm d).1.map
      (MonoidHom.snd ternaryRegularAction (Equiv.Perm (Fin b))) = d.1 :=
  fusionQuotientGraph_complement (MonoidHom.id ternaryRegularAction) Function.surjective_id _ _

theorem c3TrivialLow_local_orderSum_le (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop) (s : ℕ) :
    ∑ᶠ H : {H // C3TrivialLowPredicate b P H}, (Nat.card H.1 : ℝ) ^ s ≤
      3 ^ s * (2 : ℝ) ^ ((6 : ℝ) / 25 * b) * orderMoment s b := by
  let e := c3TrivialLowDataEquiv b P
  rw [← finsum_comp_equiv e.symm]
  calc
    _ ≤ ∑ᶠ d : C3TrivialCharacterData b (C3TrivialLowSurvival b P),
        3 ^ s * (Nat.card d.1 : ℝ) ^ s := by
      apply finsum_le_finsum_of_le
      intro d
      have h := c3_card_pow_le b (e.symm d).1 s
      rwa [c3TrivialLowDataEquiv_symm_complement b P d] at h
    _ = ∑ᶠ K : Subgroup (Equiv.Perm (Fin b)),
        ∑ᶠ _χ : {χ : {χ : PrimeCharacters 3 K // χ ≠ 0} //
          C3TrivialLowSurvival b P (c3PhysicalCharacterGraph K χ.1)},
          3 ^ s * (Nat.card K : ℝ) ^ s :=
      finsum_sigma_eq (fun d : C3TrivialCharacterData b (C3TrivialLowSurvival b P) =>
        3 ^ s * (Nat.card d.1 : ℝ) ^ s)
    _ ≤ ∑ᶠ K : Subgroup (Equiv.Perm (Fin b)),
        3 ^ s * (2 : ℝ) ^ ((6 : ℝ) / 25 * b) * (Nat.card K : ℝ) ^ s := by
      apply finsum_le_finsum_of_le
      intro K
      rw [finsum_const_eq]
      have h := c3TrivialLow_character_fibre_card_le b P K
      calc
        _ ≤ (2 : ℝ) ^ ((6 : ℝ) / 25 * b) * (3 ^ s * (Nat.card K : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring
    _ = _ := by rw [orderMoment, mul_finsum]

theorem c3TrivialLow_physical_orderSum_le (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural ternaryRegularAction P) (s : ℕ) :
    familyOrderSum s (FusionOrbitFamily ternaryRegularAction (C3TrivialLowPredicate b P)) ≤
      ((b + 3).factorial : ℝ) / (6 * b.factorial) *
        (3 ^ s * (2 : ℝ) ^ ((6 : ℝ) / 25 * b) * orderMoment s b) :=
  (c3_pointing_orderSum_le b _ (c3TrivialLowPredicate_natural b P hP) s).trans
    (mul_le_mul_of_nonneg_left (c3TrivialLow_local_orderSum_le b P s) (by positivity))

/-! ### The accepted family -/

theorem c3Accepted_physical_orderSum_le (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop) (s : ℕ) :
    familyOrderSum s (FusionOrbitFamily ternaryRegularAction
        (FusionAcceptedOrbitPredicate ternaryRegularAction P)) ≤
      familyOrderSum s (FusionOrbitFamily ternaryRegularAction (C3DirectAxisPredicate b P)) +
      familyOrderSum s (FusionOrbitFamily ternaryRegularAction (C3TrivialLowPredicate b P)) +
      familyOrderSum s (FusionOrbitFamily ternaryRegularAction (C3TrivialHighPredicate b P)) := by
  have h := familyOrderSum_union_le s _ (c3PhysicalBranchFamily b P)
    (c3Accepted_physical_three_way_cover b P)
  refine h.trans_eq ?_
  rw [show (Finset.univ : Finset C3PhysicalBranch) =
    {C3PhysicalBranch.direct, C3PhysicalBranch.low, C3PhysicalBranch.high} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [c3PhysicalBranchFamily]
  ring

/-- The weighted residual kernel: the direct row plus the trivial-low row. -/
def c3ResidualOrderKernel (s b : ℕ) : ℝ :=
  weightedWidthColdKernel s b 3 (3 ^ s) 6 0 +
    weightedWidthColdKernel s b 3 (3 ^ s) 6 ((6 : ℝ) / 25)

theorem c3ResidualOrderKernel_nonneg (s b : ℕ) : 0 ≤ c3ResidualOrderKernel s b :=
  add_nonneg (weightedWidthColdKernel_nonneg s b 3 (by positivity) (by norm_num))
    (weightedWidthColdKernel_nonneg s b 3 (by positivity) (by norm_num))

theorem c3ResidualOrderKernel_eventually (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ b : ℕ in atTop,
      c3ResidualOrderKernel s b ≤ C * (2 : ℝ) ^ (-κ * (b : ℝ)) := by
  have hh : (halfDegree 3 : ℝ) = 1 := by norm_num [halfDegree]
  obtain ⟨C₁, hC₁, h₁⟩ := weightedWidthColdKernel_eventually s 3 (D := 3 ^ s) (a := 6)
    (α := 0) (by positivity) (by norm_num) (by rw [hh]; norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := weightedWidthColdKernel_eventually s 3 (D := 3 ^ s) (a := 6)
    (α := (6 : ℝ) / 25) (by positivity) (by norm_num) (by rw [hh]; norm_num)
  refine ⟨C₁ + C₂, 1 / 200, by positivity, by norm_num, ?_⟩
  filter_upwards [h₁, h₂] with b hb₁ hb₂
  rw [hh] at hb₁ hb₂
  have hmono : ∀ x : ℝ, 1 / 200 ≤ x →
      (2 : ℝ) ^ (-x * (b : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 200) * (b : ℝ)) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)])
  have e₁ := hb₁.trans (mul_le_mul_of_nonneg_left (hmono _ (by norm_num)) hC₁.le)
  have e₂ := hb₂.trans (mul_le_mul_of_nonneg_left (hmono _ (by norm_num)) hC₂.le)
  unfold c3ResidualOrderKernel
  calc
    _ ≤ C₁ * (2 : ℝ) ^ (-(1 / 200) * (b : ℝ)) + C₂ * (2 : ℝ) ^ (-(1 / 200) * (b : ℝ)) :=
      add_le_add e₁ e₂
    _ = _ := by ring

/-- The weighted residual row for an accepted family whose high branch is empty. -/
theorem c3Accepted_physical_orderBound (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural ternaryRegularAction P)
    (hhigh : FusionOrbitFamily ternaryRegularAction (C3TrivialHighPredicate b P) = ∅)
    (s : ℕ) :
    familyOrderSum s (FusionOrbitFamily ternaryRegularAction
        (FusionAcceptedOrbitPredicate ternaryRegularAction P)) / weightedBenchmark s (b + 3) ≤
      c3ResidualOrderKernel s b * orderMomentRatio s b := by
  have h := c3Accepted_physical_orderSum_le b P s
  have hz : familyOrderSum s (FusionOrbitFamily ternaryRegularAction
      (C3TrivialHighPredicate b P)) = 0 := by
    unfold familyOrderSum
    rw [hhigh]
    exact finsum_of_isEmpty _
  rw [hz, add_zero] at h
  have hd := c3DirectAxis_physical_orderSum_le b P hP s
  have hl := c3TrivialLow_physical_orderSum_le b P hP s
  have hB := weightedBenchmark_pos s b
  have hB' := weightedBenchmark_pos s (b + 3)
  calc
    _ ≤ (((b + 3).factorial : ℝ) / (6 * b.factorial) * (3 ^ s * orderMoment s b) +
          ((b + 3).factorial : ℝ) / (6 * b.factorial) *
            (3 ^ s * (2 : ℝ) ^ ((6 : ℝ) / 25 * b) * orderMoment s b)) /
        weightedBenchmark s (b + 3) :=
      div_le_div_of_nonneg_right (h.trans (add_le_add hd hl)) hB'.le
    _ = _ := by
      unfold c3ResidualOrderKernel weightedWidthColdKernel weightedWidthPointingRatio
        orderMomentRatio
      simp only [zero_mul, Real.rpow_zero, mul_one]
      have hf : (b.factorial : ℝ) ≠ 0 := by positivity
      field_simp

/-! ### The forward estimate -/

/-- The weighted ratio of an accepted regular C3 family at ambient degree `n`. -/
def c3AcceptedOrderRatio
    (Q : ∀ b : ℕ, Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (s n : ℕ) : ℝ :=
  if 3 ≤ n then
    familyOrderSum s (FusionOrbitFamily ternaryRegularAction
      (FusionAcceptedOrbitPredicate ternaryRegularAction (Q (n - 3)))) / weightedBenchmark s n
  else 0

def c3ResidualOrderRow (s n m : ℕ) : ℝ :=
  fusionForwardRow (fun _ : Unit => 3) (fun _ b => c3ResidualOrderKernel s b) n m

/-- The weighted forward estimate of an accepted regular C3 family with empty high branches. -/
def c3AcceptedOrderEstimate
    (Q : ∀ b : ℕ, Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (hQ : ∀ b, FusionOrbitNatural ternaryRegularAction (Q b))
    (hhigh : ∀ b, FusionOrbitFamily ternaryRegularAction (C3TrivialHighPredicate b (Q b)) = ∅)
    (s : ℕ) : OrderForwardEstimate s (c3AcceptedOrderRatio Q s) :=
  OrderForwardEstimate.ofRow (c3ResidualOrderRow s) 3
    (fun n m => fusionForwardRow_nonneg _ _ (fun _ b => c3ResidualOrderKernel_nonneg s b) n m)
    (fun n hn => by
      have hrow := fusionForwardRow_weighted_sum (fun _ : Unit => 3)
        (fun _ b => c3ResidualOrderKernel s b) (fun _ => by norm_num)
        (orderMomentRatio s) n (fun _ => hn)
      simp only [Fintype.sum_unique] at hrow
      unfold c3ResidualOrderRow
      rw [hrow]
      unfold c3AcceptedOrderRatio
      rw [if_pos hn]
      have h := c3Accepted_physical_orderBound (n - 3) (Q (n - 3)) (hQ _) (hhigh _) s
      rwa [Nat.sub_add_cancel hn] at h)
    (fusionForwardRow_decay (fun _ : Unit => 3) (fun _ b => c3ResidualOrderKernel s b)
      (fun _ => by norm_num) (fun _ => c3ResidualOrderKernel_eventually s))

end SymmetricSubgroupAsymptotics.OrderMoments

end
