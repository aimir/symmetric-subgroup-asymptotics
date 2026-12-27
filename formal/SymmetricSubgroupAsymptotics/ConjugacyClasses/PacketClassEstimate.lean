import SymmetricSubgroupAsymptotics.OrderMoments.PacketOrderEstimate
import SymmetricSubgroupAsymptotics.ConjugacyClasses.PacketClassModels
import SymmetricSubgroupAsymptotics.ConjugacyClasses.PacketClassNumerics
import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassForwardEstimates

/-!
# The degree-three packet against the class benchmark

The class form of `PacketOrderEstimate`. Every packet subgroup lies in the assembled family of its
repeated regular-`C₃` profile (`purePresentation`, `positivePresentation_of_sufficientHead`), so
the class sum of the packet is at most the sum of the class sums of the profiles
(`packet_classSum_le`). The class bounds of `PacketClassModels` give the class recurrence, and the
rows of `PacketClassNumerics` decay.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments OrderFrontierClosure Non2UnipotentPrefixFiniteMenu OutsideOrderPartition

/-- The class ratio of the degree-three packet. -/
def packetClassRatio (s n : ℕ) : ℝ :=
  familyClassSum s (PacketSet n) / classBenchmark s n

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

/-- The assembled family of each repeated regular-`C₃` profile in degree `n`. -/
def packetProfileSet (n : ℕ) :
    RepeatedC3PureProfileIndex n ⊕ RepeatedC3PositiveProfileIndex n →
      Set (Subgroup (Equiv.Perm (Fin n)))
  | .inl p => assembledSet (RepeatedC3PureProfile.modelPredicate p.c) (Fin n)
  | .inr p => assembledSet (RepeatedC3TailProfile.modelPredicate p.c (3 * p.m / 20) p.m) (Fin n)

/-- Every packet subgroup lies in the assembled family of its profile. -/
theorem packet_cover
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (n : ℕ) :
    ∀ H ∈ PacketSet n, ∃ i, H ∈ packetProfileSet n i := by
  intro H hH
  let G : PreE7SmallC3PacketSubgroupSet n := (packetSetEquiv n).symm ⟨H, hH⟩
  by_cases h0 : RepeatedC3TailPhysical.tailDegree G.1.1 = 0
  · let z := purePresentation (⟨G, h0⟩ : PreE7SmallC3PacketPure n)
    exact ⟨.inl z.1, mem_assembledSet z.2⟩
  · let z := positivePresentation_of_sufficientHead hChief hWeight hindex published8 h18
      (⟨G, Nat.pos_of_ne_zero h0⟩ : PreE7SmallC3PacketPositive n)
    exact ⟨.inr z.1, mem_assembledSet z.2⟩

/-- The class sum of the packet, profile by profile. -/
theorem packet_classSum_le
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s n : ℕ) :
    familyClassSum s (PacketSet n) ≤
      (∑ p : RepeatedC3PureProfileIndex n,
          ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
            ((((p.c : ℕ) + 1) * 3 ^ ((p.c : ℕ) * p.c / 4 + p.c) : ℕ) : ℝ)) +
        ∑ p : RepeatedC3PositiveProfileIndex n,
          ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
              ((((p.c : ℕ) + 1) *
                3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) : ℝ) *
            classMoment s p.m := by
  have h := familyClassSum_union_le s (PacketSet n) (packetProfileSet n)
    (packet_cover hChief hWeight hindex published8 h18 n)
  rw [Fintype.sum_sum_type] at h
  refine h.trans (add_le_add (Finset.sum_le_sum fun p _ => ?_)
    (Finset.sum_le_sum fun p _ => ?_))
  · exact RepeatedC3PureClass.assembled_classSum_le p.c s (pureChart p)
  · exact RepeatedC3TailClass.assembled_classSum_le p.c (3 * p.m / 20) p.m s (positiveChart p)

/-- One positive profile, normalized by the class benchmark. -/
theorem packetPositive_classNormalized_eq (s : ℕ) {n : ℕ}
    (p : RepeatedC3PositiveProfileIndex n) :
    ((3 : ℝ) ^ (p.c : ℕ)) ^ s *
          ((((p.c : ℕ) + 1) *
            3 ^ ((p.c : ℕ) * p.c / 4 + p.c + (3 * (p.m : ℕ) / 20) * p.c) : ℕ) : ℝ) *
        classMoment s p.m / classBenchmark s n =
      packetPositiveClassCoefficient s p * classMomentRatio s p.m := by
  have hn' : (p.m : ℕ) + 3 * (p.c : ℕ) = n := by
    have h := p.degree_eq
    omega
  have hBm := classBenchmark_pos s p.m
  have hBn := classBenchmark_pos s n
  unfold packetPositiveClassCoefficient classWidthPointingRatio classMomentRatio
  rw [hn']
  field_simp
  try ring

/-- The class recurrence of the packet. -/
theorem packetClassRatio_recurrence
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s n : ℕ) :
    packetClassRatio s n ≤ packetPureClassScalar s n +
      ∑ m ∈ Finset.range n, packetPositiveClassKernel s n m * classMomentRatio s m := by
  have hB := classBenchmark_pos s n
  unfold packetClassRatio
  refine (div_le_div_of_nonneg_right
    (packet_classSum_le hChief hWeight hindex published8 h18 s n) hB.le).trans ?_
  rw [add_div]
  apply add_le_add
  · unfold packetPureClassScalar
    rw [Finset.sum_div]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro p _
    push_cast
    ring
  · rw [Finset.sum_div]
    apply le_of_eq
    calc
      _ = ∑ p : RepeatedC3PositiveProfileIndex n,
          packetPositiveClassCoefficient s p * classMomentRatio s p.m :=
        Finset.sum_congr rfl fun p _ => packetPositive_classNormalized_eq s p
      _ = _ := by
        unfold packetPositiveClassKernel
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

/-- The class forward estimate of the degree-three packet. -/
noncomputable def packetClassEstimate
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s : ℕ) :
    ClassForwardEstimate s (packetClassRatio s) := by
  let es := eventually_atTop.mp (packetPureClassScalar_eventually s)
  let er := eventually_atTop.mp (packetPositiveClassRow_eventually s)
  let Ns : ℕ := es.choose
  let Nr : ℕ := er.choose
  have hs := es.choose_spec
  have hr := er.choose_spec
  refine
    { scalar := packetPureClassScalar s
      kernel := packetPositiveClassKernel s
      threshold := max Ns Nr
      rate := 1 / 1000
      scalarConst := eulerProduct⁻¹
      rowConst := 4 * (weightedPointingConstant s * eulerProduct⁻¹ ^ 2 * (2 : ℝ) ^ 11)
      rate_pos := by norm_num
      scalarConst_pos := inv_pos.mpr euler_positive
      rowConst_nonneg := ?_
      kernel_nonneg := fun n _ m _ => packetPositiveClassKernel_nonneg s n m
      recurrence := fun n _ =>
        packetClassRatio_recurrence hChief hWeight hindex published8 h18 s n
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

end SymmetricSubgroupAsymptotics

end
