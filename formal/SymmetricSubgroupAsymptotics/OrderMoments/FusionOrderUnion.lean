module

public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderKernels
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedSums
public import SymmetricSubgroupAsymptotics.Capacity.FusionDirectPhysicalUnion
public import SymmetricSubgroupAsymptotics.Capacity.FusionWidthPhysical

@[expose] public section

/-!
# Order sums over physical unions

`familyOrderSum s F` is the sum of `|H|^s` over a family `F` of subgroups. For `s = 0` it is
the number of subgroups in `F` (`familyOrderSum_zero`). This file proves its forms of the
union bound, of relabelling, and of the direct physical recurrence
(`fusionPhysicalUnion_direct_orderRecurrence`). The order `|U|^s` of the original action
enters the kernel coefficient.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- The sum of `|H|^s` over a family of subgroups. -/
def familyOrderSum (s : ℕ) {G : Type*} [Group G] (F : Set (Subgroup G)) : ℝ :=
  ∑ᶠ H : F, (Nat.card H.1 : ℝ) ^ s

section Family

variable {G : Type*} [Group G] [Finite G]

theorem familyOrderSum_nonneg (s : ℕ) (F : Set (Subgroup G)) : 0 ≤ familyOrderSum s F := by
  unfold familyOrderSum
  exact finsum_nonneg fun H => by positivity

theorem familyOrderSum_zero (F : Set (Subgroup G)) :
    familyOrderSum 0 F = Nat.card F := by
  unfold familyOrderSum
  simp only [pow_zero]
  letI := Fintype.ofFinite F
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

theorem familyOrderSum_mono (s : ℕ) {F A : Set (Subgroup G)} (h : F ⊆ A) :
    familyOrderSum s F ≤ familyOrderSum s A :=
  finsum_le_of_injective (f := Set.inclusion h) (Set.inclusion_injective h)
    (fun _ => by positivity) (fun _ => le_rfl)

/-- The weighted form of `fusionPhysicalUnion_card_le`. -/
theorem familyOrderSum_union_le (s : ℕ) {ι : Type*} [Fintype ι] (F : Set (Subgroup G))
    (A : ι → Set (Subgroup G)) (hcover : ∀ H ∈ F, ∃ i, H ∈ A i) :
    familyOrderSum s F ≤ ∑ i, familyOrderSum s (A i) := by
  let B : Set (Subgroup G) := {H | ∃ i, H ∈ A i}
  have hFB : familyOrderSum s F ≤ familyOrderSum s B :=
    familyOrderSum_mono s (fun H hH => hcover H hH)
  let f : (Σ i, A i) → B := fun d => ⟨d.2.1, d.1, d.2.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨H, i, hi⟩
    exact ⟨⟨i, H, hi⟩, rfl⟩
  have hBA : familyOrderSum s B ≤ ∑ᶠ d : (Σ i, A i), (Nat.card d.2.1 : ℝ) ^ s :=
    finsum_le_of_surjective hf (fun _ => by positivity) (fun _ => le_rfl)
  rw [finsum_sigma_eq, finsum_eq_sum_of_fintype] at hBA
  exact hFB.trans hBA

end Family

/-- Relabelling the points does not change orders. -/
theorem familyOrderSum_relabel (s : ℕ) {X Y : Type*} [Finite X] [Finite Y] (e : X ≃ Y)
    (F : Set (Subgroup (Equiv.Perm X))) :
    familyOrderSum s (FusionRelabelledFamily e F) = familyOrderSum s F := by
  let f : F → FusionRelabelledFamily e F := fun H => ⟨relabelSubgroup e H.1, H, rfl⟩
  have hinj : Function.Injective f := fun x y h =>
    Subtype.ext ((relabelSubgroup e).injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective f := by
    rintro ⟨K, H, rfl⟩
    exact ⟨H, rfl⟩
  have hcard : ∀ H : F, (Nat.card (f H).1 : ℝ) ^ s = (Nat.card H.1 : ℝ) ^ s := by
    intro H
    change (Nat.card (relabelSubgroup e H.1) : ℝ) ^ s = _
    rw [card_relabelSubgroup']
  apply le_antisymm
  · exact finsum_le_of_surjective hsurj (fun _ => by positivity) (fun H => (hcard H).le)
  · exact finsum_le_of_injective hinj (fun _ => by positivity) (fun H => (hcard H).ge)

theorem familyOrderSum_canonical (s : ℕ) {h n : ℕ} (U : Subgroup (Equiv.Perm (Fin (2 * h))))
    (hn : 2 * h ≤ n) (P : Subgroup (U × Equiv.Perm (Fin (n - 2 * h))) → Prop) :
    familyOrderSum s (FusionCanonicalFamily U hn P) =
      ∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s :=
  familyOrderSum_relabel s _ _

theorem familyOrderSum_widthCanonical (s : ℕ) {w n : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (hn : w ≤ n) (P : Subgroup (U × Equiv.Perm (Fin (n - w))) → Prop) :
    familyOrderSum s (FusionWidthCanonicalFamily U hn P) =
      ∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s :=
  familyOrderSum_relabel s _ _

/-! ### Direct rows -/

theorem weightedDirectKernel_mul_left (s b h v : ℕ) (c D a e : ℝ) :
    weightedDirectKernel s b h v (c * D) a e = c * weightedDirectKernel s b h v D a e := by
  unfold weightedDirectKernel fusionLocalFactor
  ring

/-- The weighted form of `fusionFiniteDirectRow`. -/
def weightedFiniteDirectRow (s : ℕ) {ι : Type*} [Fintype ι] (h v : ι → ℕ)
    (D a e : ι → ℝ) (n m : ℕ) : ℝ :=
  ∑ i, if 2 * h i ≤ n ∧ n - 2 * h i + v i = m then
    weightedDirectKernel s (n - 2 * h i) (h i) (v i) (D i) (a i) (e i) else 0

theorem weightedFiniteDirectRow_nonneg (s : ℕ) {ι : Type*} [Fintype ι]
    (h v : ι → ℕ) (D a e : ι → ℝ)
    (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i) (n m : ℕ) :
    0 ≤ weightedFiniteDirectRow s h v D a e n m := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact weightedDirectKernel_nonneg _ _ _ _ (hD i) (ha i)
  · exact le_rfl

theorem weightedFiniteDirectRow_forward (s : ℕ) {ι : Type*} [Fintype ι]
    (h v : ι → ℕ) (D a e : ι → ℝ) (hv : ∀ i, v i < 2 * h i)
    {n m : ℕ} (hnm : n ≤ m) : weightedFiniteDirectRow s h v D a e n m = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hi : ¬(2 * h i ≤ n ∧ n - 2 * h i + v i = m) := by
    have := hv i
    omega
  simp only [if_neg hi]

theorem weightedFiniteDirectRow_weighted_sum (s : ℕ) {ι : Type*} [Fintype ι]
    (h v : ι → ℕ) (D a e : ι → ℝ) (hv : ∀ i, v i < 2 * h i)
    (f : ℕ → ℝ) (n : ℕ) (hn : ∀ i, 2 * h i ≤ n) :
    ∑ m ∈ Finset.range n, weightedFiniteDirectRow s h v D a e n m * f m =
      ∑ i, weightedDirectKernel s (n - 2 * h i) (h i) (v i) (D i) (a i) (e i) *
        f (n - 2 * h i + v i) := by
  simp only [weightedFiniteDirectRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hi : n - 2 * h i + v i < n := by have := hv i; have := hn i; omega
  rw [Finset.sum_eq_single (n - 2 * h i + v i)]
  · rw [if_pos ⟨hn i, rfl⟩]
  · intro m _ hm
    have hne : ¬(2 * h i ≤ n ∧ n - 2 * h i + v i = m) := by omega
    simp only [if_neg hne, zero_mul]
  · simp [Finset.mem_range.mpr hi]

/-- The weighted form of `fusionFiniteDirectRow_decay`. -/
theorem weightedFiniteDirectRow_decay (s : ℕ) {ι : Type*} [Fintype ι]
    (h v r : ι → ℕ) (D a e : ι → ℝ)
    (hv : ∀ i, v i < 2 * h i) (hvr : ∀ i, v i = 2 * r i)
    (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i) (he : ∀ i, 0 < e i) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, weightedFiniteDirectRow s h v D a e n m ≤
        C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  have hr : ∀ i, r i ≤ h i := by
    intro i
    have := hv i
    have := hvr i
    omega
  obtain ⟨C, κ, hC, hκ, hbound⟩ :=
    weightedDirectKernel_shifted_finite_sum s h r D a e hr hD ha he
  refine ⟨C, κ, hC, hκ, ?_⟩
  filter_upwards [hbound,
    Filter.eventually_all.mpr (fun i => eventually_ge_atTop (2 * h i))] with n hn hw
  have hid := weightedFiniteDirectRow_weighted_sum s h v D a e hv (fun _ => 1) n hw
  have hb : (∑ i, weightedDirectKernel s (n - 2 * h i) (h i) (v i) (D i) (a i) (e i)) ≤
      C * (2 : ℝ) ^ (-κ * (n : ℝ)) := by simpa only [hvr] using hn
  simpa only [mul_one] using hid.le.trans (by simpa only [mul_one] using hb)

/-- A row whose sum decays exponentially is eventually at most `1/2`. -/
theorem eventually_half_of_decay {x : ℕ → ℝ}
    (hx : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, x n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, x n ≤ 1 / 2 := by
  obtain ⟨C, κ, hC, hκ, hbound⟩ := hx
  filter_upwards [hbound, eventually_exponential_le_inv_rpow hκ 1,
    eventually_ge_atTop (max 1 ⌈2 * C⌉₊)] with n hn hexp hlarge
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hlarge
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnC : 2 * C ≤ (n : ℝ) := (Nat.le_ceil (2 * C)).trans
    (by exact_mod_cast (le_max_right _ _).trans hlarge)
  rw [Real.rpow_one] at hexp
  apply hn.trans ((mul_le_mul_of_nonneg_left hexp hC.le).trans ?_)
  rw [mul_one_div]
  exact (div_le_iff₀ hnpos).mpr (by linarith)

theorem weightedFiniteDirectRow_contractive (s : ℕ) {ι : Type*} [Fintype ι]
    (h v r : ι → ℕ) (D a e : ι → ℝ)
    (hv : ∀ i, v i < 2 * h i) (hvr : ∀ i, v i = 2 * r i)
    (hD : ∀ i, 0 ≤ D i) (ha : ∀ i, 0 < a i) (he : ∀ i, 0 < e i) :
    ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, weightedFiniteDirectRow s h v D a e n m ≤ 1 / 2 :=
  eventually_half_of_decay (weightedFiniteDirectRow_decay s h v r D a e hv hvr hD ha he)

section PhysicalMenu

variable {ι : Type*} [Fintype ι] (h : ι → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (2 * h i))))

/-- The weighted form of `fusionPhysicalDirectRow`. The order `|U_i|^s` of each original
action multiplies its coefficients. -/
def weightedPhysicalDirectRow (s : ℕ)
    (v : ∀ i, {N : Subgroup (U i) // N.Normal} → ℕ)
    (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ) (n m : ℕ) : ℝ :=
  weightedFiniteDirectRow s (fun j : FusionPhysicalMenuAxis h U => h j.1)
    (fun j => v j.1 j.2) (fun j => (Nat.card (U j.1) : ℝ) ^ s * D j.1 j.2)
    (fun j => fusionPhysicalMenuDivisor h U j.1) (fun j => e j.1 j.2) n m

theorem weightedPhysicalDirectRow_nonneg (s : ℕ)
    (v : ∀ i, {N : Subgroup (U i) // N.Normal} → ℕ)
    (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ)
    (hD : ∀ i N, 0 ≤ D i N) (n m : ℕ) :
    0 ≤ weightedPhysicalDirectRow h U s v D e n m :=
  weightedFiniteDirectRow_nonneg s (fun j : FusionPhysicalMenuAxis h U => h j.1)
    (fun j => v j.1 j.2) (fun j => (Nat.card (U j.1) : ℝ) ^ s * D j.1 j.2)
    (fun j => fusionPhysicalMenuDivisor h U j.1) (fun j => e j.1 j.2)
    (fun j => mul_nonneg (by positivity) (hD j.1 j.2))
    (fun j => fusionPhysicalMenuDivisor_pos h U j.1) n m

theorem weightedPhysicalDirectRow_forward (s : ℕ)
    (v : ∀ i, {N : Subgroup (U i) // N.Normal} → ℕ)
    (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ)
    (hv : ∀ i N, v i N < 2 * h i) {n m : ℕ} (hnm : n ≤ m) :
    weightedPhysicalDirectRow h U s v D e n m = 0 :=
  weightedFiniteDirectRow_forward s (fun j : FusionPhysicalMenuAxis h U => h j.1)
    (fun j => v j.1 j.2) (fun j => (Nat.card (U j.1) : ℝ) ^ s * D j.1 j.2)
    (fun j => fusionPhysicalMenuDivisor h U j.1) (fun j => e j.1 j.2)
    (fun j => hv j.1 j.2) hnm

theorem weightedPhysicalDirectRow_decay (s : ℕ)
    (v r : ∀ i, {N : Subgroup (U i) // N.Normal} → ℕ)
    (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ)
    (hv : ∀ i N, v i N < 2 * h i) (hvr : ∀ i N, v i N = 2 * r i N)
    (hD : ∀ i N, 0 ≤ D i N) (he : ∀ i N, 0 < e i N) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, weightedPhysicalDirectRow h U s v D e n m ≤
        C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  weightedFiniteDirectRow_decay s (fun j : FusionPhysicalMenuAxis h U => h j.1)
    (fun j => v j.1 j.2) (fun j => r j.1 j.2) (fun j => (Nat.card (U j.1) : ℝ) ^ s * D j.1 j.2)
    (fun j => fusionPhysicalMenuDivisor h U j.1) (fun j => e j.1 j.2)
    (fun j => hv j.1 j.2) (fun j => hvr j.1 j.2)
    (fun j => mul_nonneg (by positivity) (hD j.1 j.2))
    (fun j => fusionPhysicalMenuDivisor_pos h U j.1) (fun j => he j.1 j.2)

/-- The weighted form of `fusionPhysicalUnion_direct_recurrence`. The local envelopes are
the unweighted ones. The first moments carry `|J|^s`. -/
theorem fusionPhysicalUnion_direct_orderRecurrence (s : ℕ)
    (n : ℕ) (hn : ∀ i, 2 * h i ≤ n)
    (F : Set (Subgroup (Equiv.Perm (Fin n))))
    (P : ∀ i, Subgroup (U i × Equiv.Perm (Fin (n - 2 * h i))) → Prop)
    (hP : ∀ i, FusionOrbitNatural (U i) (P i))
    (hcover : ∀ H ∈ F, ∃ i, H ∈ FusionCanonicalFamily (U i) (hn i) (P i))
    (v : ∀ i, {N : Subgroup (U i) // N.Normal} → ℕ)
    (D e : ∀ i, {N : Subgroup (U i) // N.Normal} → ℝ)
    (Φ : ∀ i, {N : Subgroup (U i) // N.Normal} →
      Subgroup (Equiv.Perm (Fin (n - 2 * h i))) → ℝ)
    (hv : ∀ i N, v i N < 2 * h i) (hD : ∀ i N, 0 ≤ D i N)
    (henvelope : ∀ i N J, fusionSurvivingEpiCount (U i) (P i) N J ≤
      fusionLocalFactor (n - 2 * h i) (h i) (v i N) (D i N) (e i N) * Φ i N J)
    (hmoment : ∀ i N, (∑ J : Subgroup (Equiv.Perm (Fin (n - 2 * h i))),
      (Nat.card J : ℝ) ^ s * Φ i N J) ≤ orderMoment s (n - 2 * h i + v i N)) :
    familyOrderSum s F / weightedBenchmark s n ≤
      ∑ m ∈ Finset.range n, weightedPhysicalDirectRow h U s v D e n m *
        orderMomentRatio s m := by
  have hcardR := familyOrderSum_union_le s F
    (fun i => FusionCanonicalFamily (U i) (hn i) (P i)) hcover
  have hlocal (i : ι) :
      familyOrderSum s (FusionCanonicalFamily (U i) (hn i) (P i)) / weightedBenchmark s n ≤
      ∑ N : {N : Subgroup (U i) // N.Normal},
        weightedDirectKernel s (n - 2 * h i) (h i) (v i N)
          ((Nat.card (U i) : ℝ) ^ s * D i N) (fusionPhysicalMenuDivisor h U i) (e i N) *
          orderMomentRatio s (n - 2 * h i + v i N) := by
    rw [familyOrderSum_canonical]
    have hx := fusionPhysical_direct_orderSum (U i) (n - 2 * h i) (P i) (hP i) s
      (v i) (D i) (e i) (Φ i) (hD i) (henvelope i) (hmoment i)
    rw [Nat.sub_add_cancel (hn i)] at hx
    refine hx.trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro N _
    rw [weightedDirectKernel_mul_left, fusionPhysicalMenuDivisor]
    ring
  calc
    _ ≤ (∑ i, familyOrderSum s (FusionCanonicalFamily (U i) (hn i) (P i))) /
        weightedBenchmark s n :=
      div_le_div_of_nonneg_right hcardR (weightedBenchmark_pos s n).le
    _ = ∑ i, familyOrderSum s (FusionCanonicalFamily (U i) (hn i) (P i)) /
        weightedBenchmark s n := Finset.sum_div _ _ _
    _ ≤ ∑ i, ∑ N : {N : Subgroup (U i) // N.Normal},
        weightedDirectKernel s (n - 2 * h i) (h i) (v i N)
          ((Nat.card (U i) : ℝ) ^ s * D i N) (fusionPhysicalMenuDivisor h U i) (e i N) *
          orderMomentRatio s (n - 2 * h i + v i N) :=
      Finset.sum_le_sum (fun i _ => hlocal i)
    _ = _ := by
      unfold weightedPhysicalDirectRow
      rw [weightedFiniteDirectRow_weighted_sum s
        (fun j : FusionPhysicalMenuAxis h U => h j.1)
        (fun j => v j.1 j.2) (fun j => (Nat.card (U j.1) : ℝ) ^ s * D j.1 j.2)
        (fun j => fusionPhysicalMenuDivisor h U j.1) (fun j => e j.1 j.2)
        (fun j => hv j.1 j.2) _ n (fun j => hn j.1)]
      rw [Fintype.sum_sigma]

end PhysicalMenu

end SymmetricSubgroupAsymptotics.OrderMoments

end
