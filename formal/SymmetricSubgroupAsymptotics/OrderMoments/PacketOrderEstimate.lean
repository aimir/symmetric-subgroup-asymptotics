import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientC3PacketContinuationDirect
import SymmetricSubgroupAsymptotics.OrderMoments.PacketOrderModels
import SymmetricSubgroupAsymptotics.OrderMoments.PacketOrderNumerics
import SymmetricSubgroupAsymptotics.OrderMoments.OutsideOrderPartition

/-!
# The degree-three packet weighted by order

The packet splits by whether the extracted tail is empty (`preE7SmallC3PacketPartitionEquiv`).
Each part enters its repeated regular-`C₃` profile with the literal subgroup retained
(`purePresentation`, `positivePresentation_of_sufficientHead`). The weighted profile bounds of
`PacketOrderModels` then give the weighted recurrence, and the rows of `PacketOrderNumerics`
decay.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open OrderFrontierClosure Non2UnipotentPrefixFiniteMenu OutsideOrderPartition

/-- The packet as a set and as the nested subtype of the unweighted chain. -/
def packetSetEquiv (n : ℕ) : PreE7SmallC3PacketSubgroupSet n ≃ PacketSet n where
  toFun G := ⟨G.1.1, G.1.2, G.2⟩
  invFun H := ⟨⟨H.1, H.2.1⟩, H.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def positiveChart {n : ℕ} (p : RepeatedC3PositiveProfileIndex n) :
    RepeatedC3TailProfile.ModelPoints p.c p.m ≃ Fin n :=
  orbitProfileFinLabels (RepeatedC3TailProfile.points p.m)
    (RepeatedC3TailProfile.multiplicity p.c) n (by
      have hcard : Fintype.card TernaryCyclic = 3 := by
        norm_num [TernaryCyclic]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      change (p.c : ℕ) * Fintype.card TernaryCyclic +
        1 * Fintype.card (Fin (p.m : ℕ)) = n
      rw [hcard, Fintype.card_fin]
      simpa [Nat.mul_comm] using! p.degree_eq)

private def pureChart {n : ℕ} (p : RepeatedC3PureProfileIndex n) :
    RepeatedC3PureProfile.ModelPoints p.c ≃ Fin n :=
  orbitProfileFinLabels RepeatedC3PureProfile.points
    (RepeatedC3PureProfile.multiplicity p.c) n (by
      simp only [Fintype.sum_unique]
      change (p.c : ℕ) * Fintype.card TernaryCyclic = n
      norm_num [TernaryCyclic]
      simpa [Nat.mul_comm] using! p.degree_eq)

/-- The pure part of the packet, weighted by order. -/
theorem packetPure_orderSum_le (s n : ℕ) :
    ∑ᶠ G : PreE7SmallC3PacketPure n, (Nat.card G.1.1.1 : ℝ) ^ s ≤
      ∑ p : RepeatedC3PureProfileIndex n,
        ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
          (((3 * (p.c : ℕ)).factorial : ℝ) *
            ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c))) := by
  letI : ∀ p : RepeatedC3PureProfileIndex n,
      Finite (AssembledOrbitProfileOn
        (RepeatedC3PureProfile.modelPredicate p.c) (Fin n)) := fun _ => by
    unfold AssembledOrbitProfileOn
    infer_instance
  calc
    _ ≤ ∑ᶠ z : Σ p : RepeatedC3PureProfileIndex n,
          AssembledOrbitProfileOn (RepeatedC3PureProfile.modelPredicate p.c) (Fin n),
        (Nat.card z.2.1 : ℝ) ^ s := by
      refine finsum_le_of_injective purePresentation_injective (fun _ => ?_) (fun G => le_rfl)
      positivity
    _ = ∑ᶠ p : RepeatedC3PureProfileIndex n,
          ∑ᶠ H : AssembledOrbitProfileOn (RepeatedC3PureProfile.modelPredicate p.c) (Fin n),
            (Nat.card H.1 : ℝ) ^ s :=
      finsum_sigma_eq _
    _ ≤ ∑ᶠ p : RepeatedC3PureProfileIndex n,
          ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
            (((3 * (p.c : ℕ)).factorial : ℝ) *
              ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c))) :=
      finsum_le_finsum_of_le fun p =>
        RepeatedC3PureOrder.assembled_orderSum_le p.c s (pureChart p)
    _ = _ := finsum_eq_sum_of_fintype _

/-- The positive part of the packet, weighted by order. -/
theorem packetPositive_orderSum_le
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s n : ℕ) :
    ∑ᶠ G : PreE7SmallC3PacketPositive n, (Nat.card G.1.1.1 : ℝ) ^ s ≤
      ∑ p : RepeatedC3PositiveProfileIndex n,
        ((3 * (p.c : ℕ) + p.m).factorial : ℝ) *
            (((3 : ℝ) ^ (p.c : ℕ)) ^ s *
              ((((p.c : ℕ) + 1) *
                3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) : ℝ) *
              orderMoment s p.m) /
          (((6 : ℝ) ^ (p.c : ℕ) * ((p.c : ℕ).factorial : ℝ)) * ((p.m : ℕ).factorial : ℝ)) := by
  letI : ∀ p : RepeatedC3PositiveProfileIndex n,
      Finite (AssembledOrbitProfileOn
        (RepeatedC3TailProfile.modelPredicate p.c (3 * p.m / 20) p.m) (Fin n)) := fun _ => by
    unfold AssembledOrbitProfileOn
    infer_instance
  calc
    _ ≤ ∑ᶠ z : Σ p : RepeatedC3PositiveProfileIndex n,
          AssembledOrbitProfileOn
            (RepeatedC3TailProfile.modelPredicate p.c (3 * p.m / 20) p.m) (Fin n),
        (Nat.card z.2.1 : ℝ) ^ s := by
      refine finsum_le_of_injective
        (positivePresentation_injective_of_sufficientHead hChief hWeight hindex published8 h18)
        (fun _ => ?_) (fun G => le_rfl)
      positivity
    _ = ∑ᶠ p : RepeatedC3PositiveProfileIndex n,
          ∑ᶠ H : AssembledOrbitProfileOn
              (RepeatedC3TailProfile.modelPredicate p.c (3 * p.m / 20) p.m) (Fin n),
            (Nat.card H.1 : ℝ) ^ s :=
      finsum_sigma_eq _
    _ ≤ ∑ᶠ p : RepeatedC3PositiveProfileIndex n,
          ((3 * (p.c : ℕ) + p.m).factorial : ℝ) *
              (((3 : ℝ) ^ (p.c : ℕ)) ^ s *
                ((((p.c : ℕ) + 1) *
                  3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) : ℝ) *
                orderMoment s p.m) /
            (((6 : ℝ) ^ (p.c : ℕ) * ((p.c : ℕ).factorial : ℝ)) *
              ((p.m : ℕ).factorial : ℝ)) :=
      finsum_le_finsum_of_le fun p =>
        RepeatedC3TailOrder.assembled_orderSum_le p.c (3 * p.m / 20) p.m s p.m_pos
          (positiveChart p)
    _ = _ := finsum_eq_sum_of_fintype _

/-- One positive profile, normalized by the weighted benchmark. -/
theorem packetPositive_normalized_le (s : ℕ) {n : ℕ} (p : RepeatedC3PositiveProfileIndex n) :
    ((3 * (p.c : ℕ) + p.m).factorial : ℝ) *
          (((3 : ℝ) ^ (p.c : ℕ)) ^ s *
            ((((p.c : ℕ) + 1) *
              3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) : ℝ) *
            orderMoment s p.m) /
        (((6 : ℝ) ^ (p.c : ℕ) * ((p.c : ℕ).factorial : ℝ)) * ((p.m : ℕ).factorial : ℝ)) /
      weightedBenchmark s n ≤
    packetPositiveOrderCoefficient s p * orderMomentRatio s p.m := by
  have hden : (1 : ℝ) ≤ (6 : ℝ) ^ (p.c : ℕ) * ((p.c : ℕ).factorial : ℝ) := by
    have hpow : (1 : ℝ) ≤ (6 : ℝ) ^ (p.c : ℕ) := one_le_pow₀ (by norm_num)
    have hfac : (1 : ℝ) ≤ ((p.c : ℕ).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (p.c : ℕ))
    nlinarith [mul_le_mul hpow hfac (by norm_num) (by positivity)]
  have hM : 0 ≤ orderMoment s p.m := finsum_nonneg fun _ => by positivity
  have hnum : 0 ≤ ((3 * (p.c : ℕ) + p.m).factorial : ℝ) *
      (((3 : ℝ) ^ (p.c : ℕ)) ^ s *
        ((((p.c : ℕ) + 1) *
          3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) : ℝ) *
        orderMoment s p.m) := by positivity
  have hmfac : 0 < ((p.m : ℕ).factorial : ℝ) := by positivity
  have hB := weightedBenchmark_pos s n
  have hdrop :
      ((3 * (p.c : ℕ) + p.m).factorial : ℝ) *
            (((3 : ℝ) ^ (p.c : ℕ)) ^ s *
              ((((p.c : ℕ) + 1) *
                3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) : ℝ) *
              orderMoment s p.m) /
          (((6 : ℝ) ^ (p.c : ℕ) * ((p.c : ℕ).factorial : ℝ)) * ((p.m : ℕ).factorial : ℝ)) ≤
        ((3 * (p.c : ℕ) + p.m).factorial : ℝ) *
            (((3 : ℝ) ^ (p.c : ℕ)) ^ s *
              ((((p.c : ℕ) + 1) *
                3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) : ℝ) *
              orderMoment s p.m) /
          ((p.m : ℕ).factorial : ℝ) := by
    apply div_le_div_of_nonneg_left hnum hmfac
    calc
      ((p.m : ℕ).factorial : ℝ) = 1 * ((p.m : ℕ).factorial : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hden hmfac.le
  apply (div_le_div_of_nonneg_right hdrop hB.le).trans_eq
  have hn : 3 * (p.c : ℕ) + p.m = n := p.degree_eq
  have hn' : (p.m : ℕ) + 3 * p.c = n := by omega
  have hBm := weightedBenchmark_pos s p.m
  unfold packetPositiveOrderCoefficient weightedWidthPointingRatio orderMomentRatio
  rw [hn, hn']
  field_simp

/-- The weighted recurrence of the packet. -/
theorem packetOrderRatio_recurrence
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s n : ℕ) :
    packetOrderRatio s n ≤ packetPureOrderScalar s n +
      ∑ m ∈ Finset.range n, packetPositiveOrderKernel s n m * orderMomentRatio s m := by
  have hsplit : familyOrderSum s (PacketSet n) =
      (∑ᶠ G : PreE7SmallC3PacketPure n, (Nat.card G.1.1.1 : ℝ) ^ s) +
        ∑ᶠ G : PreE7SmallC3PacketPositive n, (Nat.card G.1.1.1 : ℝ) ^ s := by
    unfold familyOrderSum
    rw [← finsum_comp_equiv (packetSetEquiv n),
      ← finsum_comp_equiv (preE7SmallC3PacketPartitionEquiv n).symm, finsum_sum_eq]
    rfl
  have hpure := packetPure_orderSum_le s n
  have hpos := packetPositive_orderSum_le hChief hWeight hindex published8 h18 s n
  have hB := weightedBenchmark_pos s n
  unfold packetOrderRatio
  rw [hsplit, add_div]
  apply add_le_add
  · unfold packetPureOrderScalar
    calc
      _ ≤ (∑ p : RepeatedC3PureProfileIndex n,
          ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
            (((3 * (p.c : ℕ)).factorial : ℝ) *
              ((((p.c : ℕ) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ ((p.c : ℕ) * p.c / 4 + p.c)))) /
            weightedBenchmark s n :=
        div_le_div_of_nonneg_right hpure hB.le
      _ = _ := Finset.sum_div _ _ _
  · calc
      _ ≤ (∑ p : RepeatedC3PositiveProfileIndex n,
          ((3 * (p.c : ℕ) + p.m).factorial : ℝ) *
              (((3 : ℝ) ^ (p.c : ℕ)) ^ s *
                ((((p.c : ℕ) + 1) *
                  3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) : ℝ) *
                orderMoment s p.m) /
            (((6 : ℝ) ^ (p.c : ℕ) * ((p.c : ℕ).factorial : ℝ)) *
              ((p.m : ℕ).factorial : ℝ))) / weightedBenchmark s n :=
        div_le_div_of_nonneg_right hpos hB.le
      _ ≤ ∑ p : RepeatedC3PositiveProfileIndex n,
          packetPositiveOrderCoefficient s p * orderMomentRatio s p.m := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum fun p _ => packetPositive_normalized_le s p
      _ = _ := by
        unfold packetPositiveOrderKernel
        symm
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        have hpm : (p.m : ℕ) < n := by
          have hc : 0 < (p.c : ℕ) := p.c_pos
          have hn := p.degree_eq
          omega
        simp [hpm]

/-- The weighted forward estimate of the degree-three packet. -/
noncomputable def packetOrderEstimate
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s : ℕ) :
    OrderForwardEstimate s (packetOrderRatio s) := by
  let es := eventually_atTop.mp (packetPureOrderScalar_eventually s)
  let er := eventually_atTop.mp (packetPositiveOrderRow_eventually s)
  let Ns : ℕ := es.choose
  let Nr : ℕ := er.choose
  have hs := es.choose_spec
  have hr := er.choose_spec
  refine
    { scalar := packetPureOrderScalar s
      kernel := packetPositiveOrderKernel s
      threshold := max Ns Nr
      rate := 1 / 1000
      scalarConst := eulerProduct⁻¹
      rowConst := 4 * (weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11)
      rate_pos := by norm_num
      scalarConst_pos := inv_pos.mpr euler_positive
      rowConst_nonneg := ?_
      kernel_nonneg := fun n _ m _ => packetPositiveOrderKernel_nonneg s n m
      recurrence := fun n _ =>
        packetOrderRatio_recurrence hChief hWeight hindex published8 h18 s n
      scalar_decay := ?_
      row_decay := ?_ }
  · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (weightedPointingConstant_nonneg s)
      (pow_nonneg (inv_nonneg.mpr euler_positive.le) 2)) (by positivity))
  · intro n hn
    have h := hs n ((le_max_left Ns Nr).trans hn)
    simpa only [neg_mul] using h
  · intro n hn
    have h := hr n ((le_max_right Ns Nr).trans hn)
    simpa only [neg_mul] using h

end SymmetricSubgroupAsymptotics.OrderMoments

end
