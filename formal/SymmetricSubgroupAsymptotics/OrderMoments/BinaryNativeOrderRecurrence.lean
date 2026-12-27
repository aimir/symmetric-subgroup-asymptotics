module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16PositiveResidualOrderEstimate
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryOrbitOrderSum
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryDegreeEightOrderDirect
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryDegree16OrderDirect
public import SymmetricSubgroupAsymptotics.Binary.BinaryNativeOwnerPartition
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryErrorOrderSum

@[expose] public section

/-!
# The order-weighted binary error recurrence

Every noncritical fixed-point-free binary subgroup is assigned to the first of four owners: an
orbit of width at least 32, the order-weighted direct degree-eight family, the order-weighted
direct degree-sixteen family, or the positive S16 residual. Outside the two direct families
every eight- and sixteen-point orbit has a carrier route, so the last owner lies in the
carrier sector. The positive residual is the scalar, and the three other owners give forward
rows.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.BinaryNativeOrderRecurrence

open SymmetricSubgroupAsymptotics

local instance subgroupFinite {G : Type} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

/-! ## The four owners -/

abbrev Owner (N : ℕ) :=
  SymmetricSubgroupAsymptotics.BinaryOriginalNoncriticalPhysical.physicalFamily (2 * N) ⊕
    (BinaryDegreeEightOrderDirect.directFamily (2 * N) ⊕
      (BinaryDegree16OrderDirect.directFamily (2 * N) ⊕
        S16DirectResidualPartition.DirectPositiveResidualFamily N))

def underlying {N : ℕ} : Owner N → Subgroup (Equiv.Perm (Fin (2 * N)))
  | .inl H => H.1
  | .inr (.inl H) => H.1
  | .inr (.inr (.inl H)) => H.1
  | .inr (.inr (.inr H)) => H.1.1

/-- A binary subgroup outside the wide family and the two order-weighted direct families lies
in the carrier sector. -/
theorem residualSector_of_not_mem {N : ℕ} (H : NoncriticalBinarySubgroups N)
    (hwide : H.1 ∉
      SymmetricSubgroupAsymptotics.BinaryOriginalNoncriticalPhysical.physicalFamily (2 * N))
    (h8 : H.1 ∉ BinaryDegreeEightOrderDirect.directFamily (2 * N))
    (h16 : H.1 ∉ BinaryDegree16OrderDirect.directFamily (2 * N)) :
    S16CanonicalCarrierProfile.ResidualSector H.1 :=
  { binary := H.2.1.1
    noFixedPoints := H.2.1.2
    orbit_le := BinaryNativeOwnerPartition.orbit_le_sixteen_of_not_wide H hwide
    carrier8 := fun W ↦ BinaryDegreeEightOrderDirect.carrier_of_not_mem h8 W
    carrier16 := fun W ↦ BinaryDegree16OrderDirect.carrier_of_not_mem h16 W }

/-- The first owner of each member of the binary error family. -/
def owner {N : ℕ} (H : NoncriticalBinarySubgroups N) : Owner N := by
  by_cases hwide :
      H.1 ∈ SymmetricSubgroupAsymptotics.BinaryOriginalNoncriticalPhysical.physicalFamily (2 * N)
  · exact .inl ⟨H.1, hwide⟩
  by_cases h8 : H.1 ∈ BinaryDegreeEightOrderDirect.directFamily (2 * N)
  · exact .inr (.inl ⟨H.1, h8⟩)
  by_cases h16 : H.1 ∈ BinaryDegree16OrderDirect.directFamily (2 * N)
  · exact .inr (.inr (.inl ⟨H.1, h16⟩))
  let hres := residualSector_of_not_mem H hwide h8 h16
  have hpositive : 0 < S16JointOrbitData.oldSupport H.1 hres := by
    rcases S16DirectResidualPartition.directPositive_or_isEvenCritical H.1 hres with hp | hc
    · exact hp
    · exact False.elim (H.2.2 hc)
  exact .inr (.inr (.inr ⟨⟨H.1, hres⟩, hpositive⟩))

@[simp] theorem underlying_owner {N : ℕ} (H : NoncriticalBinarySubgroups N) :
    underlying (owner H) = H.1 := by
  unfold owner
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem owner_injective {N : ℕ} : Function.Injective (owner (N := N)) := by
  intro H K h
  apply Subtype.ext
  calc
    H.1 = underlying (owner H) := (underlying_owner H).symm
    _ = underlying (owner K) := congrArg underlying h
    _ = K.1 := underlying_owner K

/-- The order sum of the binary error family splits over the four owners. -/
theorem binaryErrorOrderSum_le (s N : ℕ) :
    binaryErrorOrderSum s N ≤
      familyOrderSum s
          (SymmetricSubgroupAsymptotics.BinaryOriginalNoncriticalPhysical.physicalFamily (2 * N)) +
        familyOrderSum s (BinaryDegreeEightOrderDirect.directFamily (2 * N)) +
        familyOrderSum s (BinaryDegree16OrderDirect.directFamily (2 * N)) +
        ∑ᶠ H : S16DirectResidualPartition.DirectPositiveResidualFamily N,
          (Nat.card H.1.1 : ℝ) ^ s := by
  have hle := finsum_le_of_injective (f := owner (N := N)) owner_injective
    (v := fun H : NoncriticalBinarySubgroups N ↦ (Nat.card H.1 : ℝ) ^ s)
    (w := fun z : Owner N ↦ (Nat.card (underlying z) : ℝ) ^ s)
    (fun _ ↦ by positivity) (fun H ↦ le_of_eq (by simp only [underlying_owner]))
  unfold binaryErrorOrderSum familyOrderSum
  refine hle.trans (le_of_eq ?_)
  rw [finsum_sum_eq, finsum_sum_eq, finsum_sum_eq]
  simp only [underlying]
  ring

/-! ## The recurrence -/

/-- The positive S16 residual, normalized by the weighted benchmark. -/
def scalar (s N : ℕ) : ℝ :=
  (∑ᶠ H : S16DirectResidualPartition.DirectPositiveResidualFamily N,
      (Nat.card H.1.1 : ℝ) ^ s) / weightedBenchmark s (2 * N)

/-- The three forward rows of the wide and direct owners. -/
def kernel (s N m : ℕ) : ℝ :=
  OrderMoments.BinaryOriginalNoncriticalPhysical.directRow s (2 * N) m +
    BinaryDegreeEightOrderDirect.directRow s (2 * N) m +
    BinaryDegree16OrderDirect.directRow s (2 * N) m

theorem kernel_nonneg (s N m : ℕ) : 0 ≤ kernel s N m :=
  add_nonneg
    (add_nonneg (OrderMoments.BinaryOriginalNoncriticalPhysical.directRow_nonneg _ _ _)
      (BinaryDegreeEightOrderDirect.directRow_nonneg _ _ _))
    (BinaryDegree16OrderDirect.directRow_nonneg _ _ _)

theorem kernel_forward (s : ℕ) {N m : ℕ} (h : 2 * N ≤ m) : kernel s N m = 0 := by
  rw [kernel, OrderMoments.BinaryOriginalNoncriticalPhysical.directRow_forward s h,
    BinaryDegreeEightOrderDirect.directRow_forward s h,
    BinaryDegree16OrderDirect.directRow_forward s h, add_zero, add_zero]

/-- The order-weighted native recurrence of the binary error family. -/
theorem recurrence (s N : ℕ) (hN : 1024 ≤ N) :
    binaryErrorOrderRatio s N ≤ scalar s N +
      ∑ m ∈ Finset.range (2 * N), kernel s N m * orderMomentRatio s m := by
  have hb := div_le_div_of_nonneg_right (binaryErrorOrderSum_le s N)
    (weightedBenchmark_pos s (2 * N)).le
  have hw := OrderMoments.BinaryOriginalNoncriticalPhysical.direct_orderRecurrence s (2 * N)
    (by omega)
  have h8 := BinaryDegreeEightOrderDirect.direct_orderRecurrence s (2 * N) (by omega)
  have h16 := BinaryDegree16OrderDirect.direct_orderRecurrence s (2 * N) (by omega)
  simp only [add_div] at hb
  unfold binaryErrorOrderRatio scalar
  simp only [kernel, add_mul, Finset.sum_add_distrib]
  linarith

/-- The three forward rows have a uniform exponential rate in the half-degree. -/
theorem kernel_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      (∑ m ∈ Finset.range (2 * N), kernel s N m) ≤ C * (2 : ℝ) ^ (-κ * (N : ℝ)) := by
  obtain ⟨Cw, kw, hCw, hkw, hw⟩ := OrderMoments.BinaryOriginalNoncriticalPhysical.directRow_decay s
  obtain ⟨C8, k8, hC8, hk8, h8⟩ := BinaryDegreeEightOrderDirect.directRow_decay s
  obtain ⟨C16, k16, hC16, hk16, h16⟩ := BinaryDegree16OrderDirect.directRow_decay s
  let κ := min kw (min k8 k16)
  have hκ : 0 < κ := lt_min hkw (lt_min hk8 hk16)
  obtain ⟨Nw, hw'⟩ := Filter.eventually_atTop.mp hw
  obtain ⟨N8, h8'⟩ := Filter.eventually_atTop.mp h8
  obtain ⟨N16, h16'⟩ := Filter.eventually_atTop.mp h16
  refine ⟨Cw + C8 + C16, κ, by positivity, hκ, ?_⟩
  filter_upwards [eventually_ge_atTop (max Nw (max N8 N16))] with N hN
  have hwN := hw' (2 * N) (by omega)
  have h8N := h8' (2 * N) (by omega)
  have h16N := h16' (2 * N) (by omega)
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hpow : ∀ k : ℝ, κ ≤ k →
      (2 : ℝ) ^ (-k * ((2 * N : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-κ * (N : ℝ)) := by
    intro k hk
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith
  have hpw := hpow kw (min_le_left _ _)
  have hp8 := hpow k8 ((min_le_right _ _).trans (min_le_left _ _))
  have hp16 := hpow k16 ((min_le_right _ _).trans (min_le_right _ _))
  calc
    _ = (∑ m ∈ Finset.range (2 * N),
          OrderMoments.BinaryOriginalNoncriticalPhysical.directRow s (2 * N) m) +
        (∑ m ∈ Finset.range (2 * N), BinaryDegreeEightOrderDirect.directRow s (2 * N) m) +
        (∑ m ∈ Finset.range (2 * N), BinaryDegree16OrderDirect.directRow s (2 * N) m) := by
      simp only [kernel, Finset.sum_add_distrib]
    _ ≤ Cw * (2 : ℝ) ^ (-kw * ((2 * N : ℕ) : ℝ)) +
        C8 * (2 : ℝ) ^ (-k8 * ((2 * N : ℕ) : ℝ)) +
        C16 * (2 : ℝ) ^ (-k16 * ((2 * N : ℕ) : ℝ)) := by linarith
    _ ≤ Cw * (2 : ℝ) ^ (-κ * (N : ℝ)) + C8 * (2 : ℝ) ^ (-κ * (N : ℝ)) +
        C16 * (2 : ℝ) ^ (-κ * (N : ℝ)) := by
      gcongr
    _ = _ := by ring

/-- The weighted positive S16 residual is exponentially small. -/
theorem eventually_scalar_le (s : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      scalar s N ≤ (2 : ℝ) ^ (-S16PositiveResidualOrderEstimate.rate * (N : ℝ)) :=
  S16PositiveResidualOrderEstimate.eventually_positiveResidual_orderSum_div_benchmark_le s

end SymmetricSubgroupAsymptotics.OrderMoments.BinaryNativeOrderRecurrence
