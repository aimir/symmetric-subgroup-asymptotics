module

public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedWideRow
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryCertificateOrderMoments
public import SymmetricSubgroupAsymptotics.Binary.BinaryOriginalWidePhysical

@[expose] public section

/-!
# The order moments of the wide binary orbit sector

The weighted form of `BinaryOriginalWidePhysical`: the subgroups with a binary orbit of
degree at least `4096`. Each accepted entry of the original wide menu carries the factor
`|U|^s` of its original action `U ≤ S_{2h}`. The local envelopes and the menu mass are the
unweighted ones, and the zero-cut moments carry `|J|^s`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-- The factor `|U|^s` of the original action of a wide menu entry. -/
def wideOrderFactor (s h : ℕ) (j : BinaryOriginalWideEntry h) : ℝ :=
  (Nat.card j.1.1.representative : ℝ) ^ s

theorem wideOrderFactor_nonneg (s h : ℕ) (j : BinaryOriginalWideEntry h) :
    0 ≤ wideOrderFactor s h j := by
  unfold wideOrderFactor
  positivity

theorem wideOrderFactor_le (s h : ℕ) (j : BinaryOriginalWideEntry h) :
    wideOrderFactor s h j ≤ ((2 * h : ℕ) : ℝ) ^ (2 * h * s) :=
  card_subgroup_perm_pow_le _ s

/-- The weighted form of `binaryOriginalWideRow`. -/
def weightedBinaryWideRow (s n m : ℕ) : ℝ :=
  weightedWideDirectRow s BinaryOriginalWideEntry.markerHalf (wideOrderFactor s)
    BinaryOriginalWideEntry.cost BinaryOriginalWideEntry.divisor BinaryOriginalWideEntry.gap n m

theorem weightedBinaryWideRow_nonneg (s n m : ℕ) : 0 ≤ weightedBinaryWideRow s n m :=
  weightedWideDirectRow_nonneg s _ _ _ _ _ (wideOrderFactor_nonneg s)
    BinaryOriginalWideEntry.cost_nonneg BinaryOriginalWideEntry.divisor_pos n m

theorem weightedBinaryWideRow_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    weightedBinaryWideRow s n m = 0 :=
  weightedWideDirectRow_forward s _ _ _ _ _ BinaryOriginalWideEntry.prefix_le hnm

/-- The weighted form of `binaryOriginalWideRow_decay`. -/
theorem weightedBinaryWideRow_decay (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ Finset.range n, weightedBinaryWideRow s n m) ≤ C * (2 : ℝ) ^ (-(n : ℝ) / 16) := by
  obtain ⟨H, _hH, hmass⟩ := BinaryOriginalWideEntry.uniform_mass_le
  exact weightedWideDirectRow_decay s _ _ _ _ _ H (wideOrderFactor_nonneg s)
    (wideOrderFactor_le s) BinaryOriginalWideEntry.cost_nonneg
    BinaryOriginalWideEntry.divisor_pos BinaryOriginalWideEntry.prefix_le
    BinaryOriginalWideEntry.gap_le (fun h _ => hmass h)

namespace BinaryOriginalWidePhysical

open SymmetricSubgroupAsymptotics.BinaryOriginalWidePhysical

local instance physicalOriginalNormal {G : Type*} [Group G]
    (N : {N : Subgroup G // N.Normal}) : N.1.Normal := N.2

/-- The weighted coefficient of an accepted entry at its actual target. -/
def entryWeight (s n h : ℕ) (j : BinaryOriginalWideEntry h) : ℝ :=
  weightedDirectKernel s (n - 2 * h) h (2 * BinaryOriginalWideEntry.markerHalf h j)
    (wideOrderFactor s h j * BinaryOriginalWideEntry.cost h j)
    (BinaryOriginalWideEntry.divisor h j) (BinaryOriginalWideEntry.gap h j) *
      orderMomentRatio s (n - 2 * h + 2 * BinaryOriginalWideEntry.markerHalf h j)

theorem entryWeight_nonneg (s n h : ℕ) (j : BinaryOriginalWideEntry h) :
    0 ≤ entryWeight s n h j :=
  mul_nonneg (weightedDirectKernel_nonneg _ _ _ _
    (mul_nonneg (wideOrderFactor_nonneg s h j) (BinaryOriginalWideEntry.cost_nonneg h j))
    (BinaryOriginalWideEntry.divisor_pos h j)) (orderMomentRatio_nonneg _ _)

/-- The weighted form of `BinaryOriginalWidePhysical.local_count_le`. -/
theorem local_orderSum_le (s : ℕ) {n h : ℕ} (hh : Admissible h) (hn : 2 * h ≤ n)
    (i : BinaryTransitiveActionClass (Fin (2 * h))) :
    familyOrderSum s (FusionCanonicalFamily i.representative hn (fun _ => True)) /
      weightedBenchmark s n ≤
        ∑ N : {N : Subgroup i.representative // N.Normal},
          entryWeight s n h (zeroEntry hh ⟨i, N⟩) := by
  rw [familyOrderSum_canonical]
  let p := pairing hh i
  let v := fun N : {N : Subgroup i.representative // N.Normal} =>
    2 * (BinaryOriginalZeroCutEntry.entry h i p N).markerHalf
  let D := fun N : {N : Subgroup i.representative // N.Normal} =>
    (BinaryOriginalZeroCutEntry.entry h i p N).cost
  let e := fun N : {N : Subgroup i.representative // N.Normal} =>
    (BinaryOriginalZeroCutEntry.entry h i p N).directGap h
  let Φ := fun (N : {N : Subgroup i.representative // N.Normal})
    (J : Subgroup (Equiv.Perm (Fin (n - 2 * h)))) => p.chosenFrame.zeroCutMomentWeight N.1 J
  have henv : ∀ N J, fusionSurvivingEpiCount i.representative (fun _ => True) N J ≤
      fusionLocalFactor (n - 2 * h) h (v N) (D N) (e N) * Φ N J := by
    intro N J
    exact BinaryOriginalZeroCutEntry.original_survivingEpiCount_le h i p N
      hh.1 hh.2 (fun _ => True) J
  have hm : ∀ N, (∑ J : Subgroup (Equiv.Perm (Fin (n - 2 * h))),
      (Nat.card J : ℝ) ^ s * Φ N J) ≤ orderMoment s (n - 2 * h + v N) := by
    intro N
    have hmoment := BinaryOriginalZeroCutEntry.orderMoment_le h i p N (n - 2 * h) 1 s hh.1
    change (∑ J : Subgroup (Equiv.Perm (Fin (n - 2 * h))),
      (Nat.card J : ℝ) ^ s * p.chosenFrame.zeroCutMomentWeight N.1 J) ≤
        orderMoment s (n - 2 * h + 2 * (BinaryOriginalZeroCutEntry.entry h i p N).markerHalf)
    rw [BinaryOriginalZeroCutEntry.prefix_eq h i p N hh.1 hh.2]
    simpa only [pow_one, one_mul] using hmoment
  have hb := fusionPhysical_direct_orderSum i.representative (n - 2 * h) (fun _ => True)
    (fun _ _ _ => trivial) s v D e Φ
    (fun N => (BinaryOriginalZeroCutEntry.entry h i p N).cost_nonneg) henv hm
  rw [Nat.sub_add_cancel hn, Finset.mul_sum] at hb
  refine hb.trans_eq (Finset.sum_congr (by ext; simp only [Finset.mem_univ]) (fun N _ => ?_))
  unfold entryWeight
  rw [weightedDirectKernel_mul_left, mul_assoc]
  rfl

/-- The weighted form of `BinaryOriginalWidePhysical.zero_sum_le`. -/
theorem zero_sum_le (s n h : ℕ) (hh : Admissible h) :
    (∑ i : BinaryTransitiveActionClass (Fin (2 * h)),
      ∑ N : {N : Subgroup i.representative // N.Normal},
        entryWeight s n h (zeroEntry hh ⟨i, N⟩)) ≤
      ∑ j : BinaryOriginalWideEntry h, entryWeight s n h j := by
  have hs : (∑ i : BinaryTransitiveActionClass (Fin (2 * h)),
      ∑ N : {N : Subgroup i.representative // N.Normal},
        entryWeight s n h (zeroEntry hh ⟨i, N⟩)) =
      ∑ j : Axis h, entryWeight s n h (zeroEntry hh j) := by
    apply Eq.trans ?_ (Fintype.sum_sigma
      (fun j : Axis h => entryWeight s n h (zeroEntry hh j))).symm
    apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
    intro i _
    apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
    intro N _
    rfl
  rw [hs]
  calc
    _ = ∑ j ∈ Finset.univ.image (zeroEntry hh), entryWeight s n h j :=
      (Finset.sum_image (zeroEntry_injective hh).injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => entryWeight_nonneg s n h j)

def widthContribution (s n h : ℕ) : ℝ :=
  if 32 ≤ h ∧ 2 * h ≤ n then ∑ j : BinaryOriginalWideEntry h, entryWeight s n h j else 0

theorem widthContribution_nonneg (s n h : ℕ) : 0 ≤ widthContribution s n h := by
  unfold widthContribution
  split_ifs
  · exact Finset.sum_nonneg (fun j _ => entryWeight_nonneg s n h j)
  · exact le_rfl

theorem row_weighted_sum (s n : ℕ) :
    (∑ m ∈ Finset.range n, weightedBinaryWideRow s n m * orderMomentRatio s m) =
      ∑ h ∈ Finset.range (n + 1), widthContribution s n h := by
  unfold weightedBinaryWideRow
  rw [weightedWideDirectRow_weighted_sum s _ _ _ _ _ BinaryOriginalWideEntry.prefix_le]
  rfl

/-- The weighted form of `BinaryOriginalWidePhysical.direct_recurrence`. -/
theorem direct_orderRecurrence (s n : ℕ) :
    familyOrderSum s (physicalFamily n) / weightedBenchmark s n ≤
      ∑ m ∈ Finset.range n, weightedBinaryWideRow s n m * orderMomentRatio s m := by
  have hc := familyOrderSum_union_le s (physicalFamily n)
    (fun j : Action n => FusionCanonicalFamily (action j)
      (width_properties j.1).2 (fun _ => True)) (cover n)
  calc
    _ ≤ (∑ j : Action n, familyOrderSum s (FusionCanonicalFamily (action j)
        (width_properties j.1).2 (fun _ => True))) / weightedBenchmark s n :=
      div_le_div_of_nonneg_right hc (weightedBenchmark_pos s n).le
    _ = ∑ h : widths n, ∑ i : BinaryTransitiveActionClass (Fin (2 * h.1)),
        familyOrderSum s (FusionCanonicalFamily i.representative
          (width_properties h).2 (fun _ => True)) / weightedBenchmark s n := by
      rw [Finset.sum_div, Fintype.sum_sigma]
      rfl
    _ ≤ ∑ h : widths n, ∑ i : BinaryTransitiveActionClass (Fin (2 * h.1)),
        ∑ N : {N : Subgroup i.representative // N.Normal},
          entryWeight s n h.1 (zeroEntry (width_properties h).1 ⟨i, N⟩) := by
      apply Finset.sum_le_sum
      intro h _
      exact Finset.sum_le_sum (fun i _ =>
        local_orderSum_le s (width_properties h).1 (width_properties h).2 i)
    _ ≤ ∑ h : widths n, ∑ j : BinaryOriginalWideEntry h.1, entryWeight s n h.1 j :=
      Finset.sum_le_sum (fun h _ => zero_sum_le s n h.1 (width_properties h).1)
    _ = ∑ h ∈ widths n, widthContribution s n h := by
      calc
        _ = ∑ h : widths n, widthContribution s n h.1 := by
          apply Finset.sum_congr rfl
          intro h _
          exact (if_pos ⟨admissible_ge (width_properties h).1, (width_properties h).2⟩).symm
        _ = _ := Finset.sum_coe_sort (widths n) (widthContribution s n)
    _ ≤ ∑ h ∈ Finset.range (n + 1), widthContribution s n h :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun h _ _ => widthContribution_nonneg s n h)
    _ = _ := (row_weighted_sum s n).symm

end BinaryOriginalWidePhysical

end SymmetricSubgroupAsymptotics.OrderMoments

end
