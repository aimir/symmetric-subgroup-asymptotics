module

public import SymmetricSubgroupAsymptotics.OrderMoments.OddMarkerOrderIncidence
public import SymmetricSubgroupAsymptotics.OrderMoments.MarkerOrderRecurrence
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderMomentAssembly
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryErrorOrderSum
public import SymmetricSubgroupAsymptotics.Markers.RepeatedMarkerOwnerBound

@[expose] public section

/-!
# The order-weighted remainder frontier

The weighted form of `RepeatedMarkerOwnerBound`. The remainder of degree `2N+ε` splits into the
subgroups outside `Fits`, the positive-defect marker family, and the zero-defect family
(`remainderOrderMomentRatio_eq`). The positive family gives the weighted marker row. In even
degree the zero-defect family lies in the binary error family. In odd degree it lies in the
singleton sector and the natural `S_3` marker sector. Each subgroup of the singleton sector is a
binary error subgroup with a fixed point added, and the marker sector is bounded in
`OddMarkerOrderIncidence`. Together they are at most `1 + 2N·3^s/3` times the binary error
ratio (`oddZero_ratio_le`).

The old count used the pair-orbit moment to keep this coefficient bounded. Here only
exponential decay of the binary error ratio is used, so the polynomial coefficient is enough.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.RemainderOrderFrontier

open RepeatedMarkerOwnerBound

local instance subgroupFinite {G : Type} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

local instance noncriticalFinite (N : ℕ) : Finite (NoncriticalBinarySubgroups N) :=
  Finite.of_injective
    (fun H : NoncriticalBinarySubgroups N => (H.val : Set (Equiv.Perm (Fin (2*N)))))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance naturalFinite (N : ℕ) : Finite (OddZeroDefectBinaryFamily.NaturalSector N) :=
  Finite.of_injective
    (fun H : OddZeroDefectBinaryFamily.NaturalSector N =>
      (H.val : Set (Equiv.Perm (Fin (2*N+1)))))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance fullFinite (N ε : ℕ) (P : Subgroup (Equiv.Perm (Fin (2*N+ε))) → Prop) :
    Finite (RepeatedMarkerZeroDefect.FullFamily N ε P) :=
  Finite.of_injective
    (fun H : RepeatedMarkerZeroDefect.FullFamily N ε P =>
      (H.1 : Set (Equiv.Perm (Fin (2*N+ε)))))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance positiveFinite (N ε : ℕ) (P : Subgroup (Equiv.Perm (Fin (2*N+ε))) → Prop) :
    Finite (RepeatedMarkerIntrinsicPositive.Family N ε P) :=
  Finite.of_injective
    (fun H : RepeatedMarkerIntrinsicPositive.Family N ε P =>
      (H.1 : Set (Equiv.Perm (Fin (2*N+ε)))))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance zeroFinite (N ε : ℕ) (P : Subgroup (Equiv.Perm (Fin (2*N+ε))) → Prop) :
    Finite (RepeatedMarkerZeroDefect.Family N ε P) :=
  Finite.of_injective
    (fun H : RepeatedMarkerZeroDefect.Family N ε P =>
      (H.1 : Set (Equiv.Perm (Fin (2*N+ε)))))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance menuPositiveFinite (N ε : ℕ) (P : Subgroup (Equiv.Perm (Fin (2*N+ε))) → Prop) :
    Finite (BinaryExteriorOrbitMenu.PositiveFamily N ε P) :=
  Finite.of_injective
    (fun H : BinaryExteriorOrbitMenu.PositiveFamily N ε P =>
      (H.1 : Set (Equiv.Perm (Fin (2*N+ε)))))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

/-! ## The odd zero-defect family -/

/-- Each subgroup of the singleton sector is a binary error subgroup with one fixed point
added, so the sector has at most `2N+1` times the binary error order sum. -/
theorem singleton_orderSum_le (N s : ℕ) :
    ∑ᶠ H : NoncriticalBinaryOddSingleton.Family N, (Nat.card H.1 : ℝ) ^ s ≤
      ((2*N+1 : ℕ) : ℝ) * binaryErrorOrderSum s N := by
  have h := finsum_le_of_surjective (SingletonExtension.decode_surjective
      (fun x : Fin (2*N+1) => finSuccEquiv' x) (fun H : NoncriticalBinarySubgroups N => H.val))
    (v := fun H : NoncriticalBinaryOddSingleton.Family N => (Nat.card H.1 : ℝ) ^ s)
    (w := fun z : Fin (2*N+1) × NoncriticalBinarySubgroups N => (Nat.card z.2.1 : ℝ) ^ s)
    (fun _ => by positivity)
    (fun z => by
      change (Nat.card ((z.2.val).map
        (SingletonExtension.extensionHom (finSuccEquiv' z.1))) : ℝ) ^ s ≤ _
      rw [Subgroup.card_map_of_injective (SingletonExtension.extensionHom_injective _)])
  refine h.trans (le_of_eq ?_)
  unfold binaryErrorOrderSum
  letI := Fintype.ofFinite (NoncriticalBinarySubgroups N)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The two zero-defect sectors, as one sum. -/
theorem sectorSum_orderSum (N s : ℕ) :
    ∑ᶠ z : OddZeroDefectBinaryFamily.SectorSum N,
        (Nat.card (OddZeroDefectBinaryFamily.subgroup N z) : ℝ) ^ s =
      ∑ᶠ H : OddZeroDefectBinaryFamily.SingletonSector N, (Nat.card H.1 : ℝ) ^ s +
        ∑ᶠ H : OddZeroDefectBinaryFamily.NaturalSector N, (Nat.card H.1 : ℝ) ^ s := by
  rw [finsum_sum_eq]
  rfl

def oddCoefficient (s N : ℕ) : ℝ := 1 + ((2*N : ℕ) : ℝ) * ((3 : ℝ) ^ s / 3)

theorem one_le_oddCoefficient (s N : ℕ) : 1 ≤ oddCoefficient s N := by
  unfold oddCoefficient
  have : (0 : ℝ) ≤ ((2*N : ℕ) : ℝ) * ((3 : ℝ) ^ s / 3) := by positivity
  linarith

/-- The weighted form of `OddZeroDefectCoverage.card_le_binaryFamily`, with both sectors
bounded. -/
theorem oddZero_orderSum_le (N s : ℕ) :
    ∑ᶠ H : OddZeroDefectCoverage.ZeroFamily N, (Nat.card H.1 : ℝ) ^ s ≤
      ((2*N+1 : ℕ) : ℝ) * oddCoefficient s N * binaryErrorOrderSum s N := by
  have h1 : ∑ᶠ H : OddZeroDefectCoverage.ZeroFamily N, (Nat.card H.1 : ℝ) ^ s ≤
      ∑ᶠ H : OddZeroDefectBinaryFamily.Family N, (Nat.card H.1 : ℝ) ^ s :=
    finsum_le_of_injective (OddZeroDefectCoverage.zeroFamilyEmbedding N).injective
      (fun _ => by positivity) (fun _ => le_rfl)
  have h2 : ∑ᶠ H : OddZeroDefectBinaryFamily.Family N, (Nat.card H.1 : ℝ) ^ s =
      ∑ᶠ z : OddZeroDefectBinaryFamily.SectorSum N,
        (Nat.card (OddZeroDefectBinaryFamily.subgroup N z) : ℝ) ^ s := by
    rw [← finsum_comp_equiv (OddZeroDefectBinaryFamily.sectorEquiv N)
      (f := fun H : OddZeroDefectBinaryFamily.Family N => (Nat.card H.1 : ℝ) ^ s)]
    rfl
  rw [h2, sectorSum_orderSum] at h1
  have hs := singleton_orderSum_le N s
  have hn := OddMarkerOrderIncidence.natural_orderSum_le N s
  change _ ≤ _ * binaryErrorOrderSum s N at hn
  refine h1.trans ((add_le_add hs hn).trans (le_of_eq ?_))
  unfold oddCoefficient
  ring

/-- The weighted odd zero-defect family is at most `1 + 2N·3^s/3` times the binary error
ratio. -/
theorem oddZero_ratio_le (N s : ℕ) :
    (∑ᶠ H : OddZeroDefectCoverage.ZeroFamily N, (Nat.card H.1 : ℝ) ^ s) /
        weightedBenchmark s (2*N+1) ≤
      oddCoefficient s N * binaryErrorOrderRatio s N := by
  have hh1 : halfDegree (2*N+1) = N := by unfold halfDegree; omega
  have hp1 : parity (2*N+1) = 1 := by unfold parity; omega
  have hh0 : halfDegree (2*N) = N := by unfold halfDegree; omega
  have hp0 : parity (2*N) = 0 := by unfold parity; omega
  set G : ℝ := (weightedGaussianSum s N : ℝ) with hG
  set C : ℝ := (weightedCriticalCoefficient s N : ℝ) with hC
  set P : ℝ := (weightedParityCoefficient s 1 N : ℝ) with hP
  have hGpos : 0 < G := by rw [hG]; exact_mod_cast weightedGaussianSum_pos s N
  have hCpos : 0 < C := by rw [hC]; exact_mod_cast weightedCriticalCoefficient_pos s N
  have hCP : C ≤ P := by rw [hC, hP]; exact_mod_cast critical_le_weightedParity s 1 N
  have hB1 : weightedBenchmark s (2*N+1) = ((2*N+1 : ℕ) : ℝ) * (2*N).factorial * G * P := by
    unfold weightedBenchmark
    rw [hh1, hp1, show 2*N+1 = (2*N)+1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hB0 : weightedBenchmark s (2*N) = ((2*N).factorial : ℝ) * G * C := by
    unfold weightedBenchmark
    rw [hh0, hp0]
    unfold weightedParityCoefficient
    simp only [zero_ne_one, false_and, if_false, add_zero]
    rfl
  have hS := binaryErrorOrderSum_nonneg s N
  have hc : 0 ≤ oddCoefficient s N := zero_le_one.trans (one_le_oddCoefficient s N)
  have hf : (0 : ℝ) < (2*N).factorial := by positivity
  have hn : (0 : ℝ) < ((2*N+1 : ℕ) : ℝ) := by positivity
  calc
    _ ≤ (((2*N+1 : ℕ) : ℝ) * oddCoefficient s N * binaryErrorOrderSum s N) /
        weightedBenchmark s (2*N+1) :=
      div_le_div_of_nonneg_right (oddZero_orderSum_le N s) (weightedBenchmark_pos _ _).le
    _ = oddCoefficient s N * (binaryErrorOrderSum s N / ((2*N).factorial * G * P)) := by
      rw [hB1]
      field_simp
    _ ≤ oddCoefficient s N * (binaryErrorOrderSum s N / ((2*N).factorial * G * C)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact div_le_div_of_nonneg_left hS (by positivity)
        (mul_le_mul_of_nonneg_left hCP (by positivity))
    _ = oddCoefficient s N * binaryErrorOrderRatio s N := by
      rw [binaryErrorOrderRatio, hB0]

/-! ## The even zero-defect family and the positive family -/

theorem evenZero_ratio_le (N s : ℕ) :
    (∑ᶠ H : OrdinaryZeroFamily N 0, (Nat.card H.1 : ℝ) ^ s) / weightedBenchmark s (2*N) ≤
      binaryErrorOrderRatio s N :=
  div_le_div_of_nonneg_right
    (finsum_le_of_injective (RepeatedMarkerZeroDefect.evenEmbedding N).injective
      (fun _ => by positivity) (fun _ => le_rfl))
    (weightedBenchmark_pos _ _).le

/-- The weighted form of `RepeatedMarkerIntrinsicPositive.positive_card_div_benchmark_le`. -/
theorem positive_ratio_le (N ε : ℕ) (hε : ε ≤ 1)
    (P : Subgroup (Equiv.Perm (Fin (2*N+ε))) → Prop) (s : ℕ) :
    (∑ᶠ H : RepeatedMarkerIntrinsicPositive.Family N ε P, (Nat.card H.1 : ℝ) ^ s) /
        weightedBenchmark s (2*N+ε) ≤
      ∑ m ∈ Finset.range (2*N+ε), MarkerKernel.kernel s N ε m * orderMomentRatio s m := by
  have h := orderSum_div_benchmark_le_row (BinaryExteriorOrbitMenu.points (2*N+ε))
    (BinaryExteriorOrbitMenu.action (2*N+ε)) N ε hε
    (BinaryExteriorOrbitMenu.action_isPGroup (2*N+ε))
    (BinaryExteriorOrbitMenu.action_transitive (2*N+ε))
    (BinaryExteriorOrbitMenu.action_separated (2*N+ε))
    (BinaryExteriorOrbitMenu.point_card_ne_one (2*N+ε))
    (BinaryExteriorOrbitMenu.point_card_ne_two (2*N+ε)) P s
  refine le_trans (div_le_div_of_nonneg_right ?_ (weightedBenchmark_pos _ _).le) h
  exact finsum_le_of_injective (RepeatedMarkerIntrinsicPositive.embedding N ε P).injective
    (fun _ => by positivity)
    (fun H => le_of_eq (by
      rw [show ((RepeatedMarkerIntrinsicPositive.embedding N ε P) H).1 = H.1 from
        RepeatedMarkerIntrinsicPositive.toPositive_val N ε P H]))

/-! ## The partition of the remainder -/

/-- The weighted form of `outsideFitsRatio`. -/
def outsideFitsOrderRatio (s N ε : ℕ) : ℝ :=
  (∑ᶠ H : OutsideFitsFamily N ε, (Nat.card H.1.1 : ℝ) ^ s) / weightedBenchmark s (2*N+ε)

theorem remainderOrderMoment_eq (s N ε : ℕ) :
    remainderOrderMoment s (2*N+ε) =
      ∑ᶠ H : OrdinaryPositiveFamily N ε, (Nat.card H.1 : ℝ) ^ s +
        ∑ᶠ H : OrdinaryZeroFamily N ε, (Nat.card H.1 : ℝ) ^ s +
        ∑ᶠ H : OutsideFitsFamily N ε, (Nat.card H.1.1 : ℝ) ^ s := by
  unfold remainderOrderMoment
  rw [← finsum_comp_equiv (ordinaryRemainderPartitionEquiv N ε).symm
      (f := fun H : OrdinaryRemainderSubgroups (2*N+ε) => (Nat.card H.1 : ℝ) ^ s),
    finsum_sum_eq,
    ← finsum_comp_equiv (RepeatedMarkerZeroDefect.partitionEquiv N ε
      (fun H => ¬ IsCriticalSubgroup (2*N+ε) H)).symm
      (f := fun H : OrdinaryFullFamily N ε =>
        (Nat.card ((ordinaryRemainderPartitionEquiv N ε).symm (.inl H)).1 : ℝ) ^ s),
    finsum_sum_eq]
  rfl

/-- The weighted remainder is at most the outside-`Fits` ratio, the marker row, and the
binary error ratio with the coefficient `1` in even degree and `1 + 2N·3^s/3` in odd degree. -/
theorem remainderOrderMomentRatio_le (s N ε : ℕ) (hε : ε ≤ 1) :
    remainderOrderMomentRatio s (2*N+ε) ≤
      outsideFitsOrderRatio s N ε +
        (∑ m ∈ Finset.range (2*N+ε), MarkerKernel.kernel s N ε m * orderMomentRatio s m) +
        (if ε = 0 then 1 else oddCoefficient s N) * binaryErrorOrderRatio s N := by
  have hpos := positive_ratio_le N ε hε (fun H => ¬ IsCriticalSubgroup (2*N+ε) H) s
  have hzero : (∑ᶠ H : OrdinaryZeroFamily N ε, (Nat.card H.1 : ℝ) ^ s) /
      weightedBenchmark s (2*N+ε) ≤
      (if ε = 0 then 1 else oddCoefficient s N) * binaryErrorOrderRatio s N := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε with h | h
    · subst h
      simpa only [if_pos, one_mul, Nat.add_zero] using evenZero_ratio_le N s
    · subst h
      simpa only [one_ne_zero, if_false] using oddZero_ratio_le N s
  unfold remainderOrderMomentRatio outsideFitsOrderRatio
  rw [remainderOrderMoment_eq, add_div, add_div]
  linarith

end SymmetricSubgroupAsymptotics.OrderMoments.RemainderOrderFrontier

end
