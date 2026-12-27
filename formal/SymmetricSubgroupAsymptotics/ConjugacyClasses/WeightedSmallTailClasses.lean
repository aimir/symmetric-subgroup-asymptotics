module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.WeightedTailOrbits
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.S16SmallTailClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.EvenWeightedClassMoment
public import SymmetricSubgroupAsymptotics.OrderMoments.WeightedSums

@[expose] public section

/-!
# Classes with a small tail, weighted by a power of their order

The subgroups of `S_{2N}` with a small tail (`S16SmallTail.SmallTail N`) have class sum
`Σ |N(H)| |H|^s / (2N)!` at most `2^{-N/8} B̃_s(2N)` for large `N`
(`eventually_weightedSmallTail_classSum_le`).

The class sum of a family is at most the sum of `|H|^s` over the classes it meets
(`familyClassSum_le_sum_classes`). The classes of a mixed profile `(p, m)`, weighted by `|H|^s`,
are at most `w(p) (2^{k(p)} 2^{2C})^s F(m) tailProfileBound (R + s) c C k`
(`weightedProfileClasses_le`), since a tail subgroup of half-support `C` has order at most
`2^{2C}`. Summing `w(p) 2^{s k(p)}` over the profiles of rank `R` gives `c̃_R(s)`, and the rank
shift by `s` costs a factor `2^{(s^2 + 1)/4}` against `G_N(s)` (`binaryGaussianSum_shift_le`).
The factor `2^{2sC}` costs at most `2^{N/8}`, since `C ≤ √N/4`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators Classical
open Filter MulAction

namespace SymmetricSubgroupAsymptotics

/-! ### Class sums as sums over classes -/

/-- The class sum of a family, weighted by `|H|^s`, is at most the sum of `|H|^s` over the
classes it meets. -/
theorem familyClassSum_le_sum_classes {X : Type} [Finite X] (s : ℕ)
    (P : Subgroup (Equiv.Perm X) → Prop) :
    familyClassSum s {H | P H} ≤ ∑ᶠ c : familyClasses P, (Nat.card c.1.out : ℝ) ^ s := by
  let Q : Subgroup (Equiv.Perm X) → Prop := fun H ↦ ∃ σ : Equiv.Perm X, P (relabelSubgroup σ H)
  have hQ : ∀ (σ : Equiv.Perm X) H, Q H → Q (relabelSubgroup σ H) := by
    rintro σ H ⟨τ, hτ⟩
    refine ⟨τ * σ⁻¹, ?_⟩
    rw [relabelSubgroup_mul, inv_mul_cancel_right]
    exact hτ
  have hPQ : {H | P H} ⊆ {H | Q H} := fun H hH ↦ ⟨1, by rw [relabelSubgroup_one]; exact hH⟩
  have hcl : familyClasses Q = familyClasses P := by
    ext c
    constructor
    · rintro ⟨H, ⟨σ, hσ⟩, rfl⟩
      exact ⟨relabelSubgroup σ H, hσ, subgroupConjClass_relabel σ H⟩
    · rintro ⟨H, hH, rfl⟩
      exact ⟨H, ⟨1, by rw [relabelSubgroup_one]; exact hH⟩, rfl⟩
  have h := sum_classTerm_mul_eq Q hQ (isGroupInvariant_orderInvariant fun n ↦ (n : ℝ) ^ s)
  have heq : familyClassSum s {H | Q H} =
      ∑ᶠ c : familyClasses Q, (Nat.card c.1.out : ℝ) ^ s := by
    refine Eq.trans ?_ h
    show ∑ᶠ H : {H // Q H}, classTerm s H.1 = _
    refine finsum_congr fun H ↦ ?_
    unfold classTerm orderInvariant
    beta_reduce
    ring
  calc
    familyClassSum s {H | P H} ≤ familyClassSum s {H | Q H} := familyClassSum_mono s hPQ
    _ = ∑ᶠ c : familyClasses Q, (Nat.card c.1.out : ℝ) ^ s := heq
    _ = _ := by rw [hcl]

namespace S16SmallTail

open S16TailMenu S16MixedProfile S16TailFamilies BinaryCarrierWord BinaryCarrierOccurrenceWord

/-! ### The classes of one mixed profile, weighted -/

/-- A tail subgroup of half-support `C` has order at most `2^{2C}`. -/
theorem card_tailFamily_le {C : ℕ} {m : TailAction → ℕ} (hm : m ∈ tailProfiles C)
    (H : Family (tailWord m (tailOccurrences m))) : Nat.card H.1 ≤ 2 ^ (2 * C) := by
  obtain ⟨u, hu, hle⟩ := card_tailProduct m (tailOccurrences m)
  rw [mem_tailProfiles.mp hm] at hle
  calc
    Nat.card H.1 ≤ Nat.card (Product (tailWord m (tailOccurrences m))) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = 2 ^ u := hu
    _ ≤ 2 ^ (2 * C) := Nat.pow_le_pow_right (by norm_num) hle

/-- The classes of subgroups of `X` full on the mixed profile `(p, m)`, weighted by `|H|^s`. -/
theorem weightedProfileClasses_le (s : ℕ) (X : Type) (C k : ℕ) (p : CriticalProfile)
    (m : TailAction → ℕ) (hm : m ∈ tailProfiles C) (hC : 1 ≤ C) (hR : 2 ≤ p.rank)
    (ht : ∀ D : ℕ, p.rank ≤ D → weightedRigidityBase s D ≤ 1)
    (hsmall : ∀ D : ℕ, p.rank ≤ D →
      (p.rank : ℝ) * 12 * weightedLargeRelationBase s D ≤ 1 / 2)
    (hk : ((24 : ℝ) * p.rank) ^ 256 ≤ (2 : ℝ) ^ k) :
    ∑ᶠ c : profileClasses p m X, (Nat.card c.1.out : ℝ) ^ s ≤
      (p.classWeight : ℝ) * ((2 : ℝ) ^ p.kernelRank * ((2 ^ (2 * C) : ℕ) : ℝ)) ^ s *
        Nat.card (Family (tailWord m (tailOccurrences m))) *
          tailProfileBound (p.rank + s) (Fintype.card (CriticalProfileNonabelianIndex p)) C k := by
  have hnat : OrbitProfileFamilyNatural mixedPoints
      (BinaryCarrierMixedProfile.multiplicity p m) mixedAction
      (fun K ↦ OrbitProfileFull mixedAction 1 K ∧ True) :=
    fun w hw K hK ↦ ⟨orbitProfileFull_family_natural _ mixedAction w hw K hK.1, trivial⟩
  haveI := finite_subgroup_perm
    (X := OrbitProfilePoints mixedPoints (BinaryCarrierMixedProfile.multiplicity p m))
  have h1 := sum_assembledOrbitProfileClasses_le (X := X) hnat s
  have h2 := weightedTailProfileOrbits_le tailPoints tailActionSubgroup p m tailAction_binary
    (tailOccurrences m) (P := fun _ ↦ True) hnat s k C (2 ^ (2 * C)) hR ht hsmall hk
    (fun H ↦ tailFamily_marks m (tailOccurrences m) C (mem_tailProfiles.mp hm) hC H)
    (fun H ↦ card_tailFamily_le hm H)
  exact h1.trans h2

/-! ### Numerics -/

/-- For large `N` and every `C ≤ √N/4`, the conditions of the weighted profile bound hold at
rank `N - C`. -/
theorem eventually_weightedTailConditions (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ C : ℕ, (C : ℝ) ≤ Real.sqrt N / 4 →
      2 ≤ N - C ∧ (∀ D : ℕ, N - C ≤ D → weightedRigidityBase s D ≤ 1) ∧
        (∀ D : ℕ, N - C ≤ D →
          ((N - C : ℕ) : ℝ) * 12 * weightedLargeRelationBase s D ≤ 1 / 2) := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (eventually_weightedRigidity_pow_le s)
  filter_upwards [eventually_ge_atTop (2 * N0 + 4)] with N hN
  intro C hCs
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hsqrt : Real.sqrt (N : ℝ) ≤ N := by
    have hss := Real.mul_self_sqrt hn0
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith
  have hC4 : 4 * C ≤ N := by
    have : (4 * C : ℝ) ≤ N := by linarith
    exact_mod_cast this
  refine ⟨by omega, fun D hD ↦ weightedRigidityBase_le_one (by omega) (hN0 D (by omega)),
    fun D hD ↦ ?_⟩
  have hD1 : 1 ≤ D := by omega
  have hP := hN0 D (by omega)
  have h := weighted_noncanonical_small hD1 hP
  have hy0 := weightedLargeBase_nonneg s D
  have hy1 := weightedLargeBase_le_one hD1 hP
  have hq0 := Real.sqrt_nonneg (weightedLargeBase s D)
  have hq1 : Real.sqrt (weightedLargeBase s D) ≤ 1 :=
    (Real.sqrt_le_sqrt hy1).trans_eq Real.sqrt_one
  have hyy : weightedLargeBase s D ≤ Real.sqrt (weightedLargeBase s D) :=
    calc
      weightedLargeBase s D =
          Real.sqrt (weightedLargeBase s D) * Real.sqrt (weightedLargeBase s D) :=
        (Real.mul_self_sqrt hy0).symm
      _ ≤ Real.sqrt (weightedLargeBase s D) * 1 := mul_le_mul_of_nonneg_left hq1 hq0
      _ = _ := mul_one _
  have hRD : ((N - C : ℕ) : ℝ) ≤ D := by exact_mod_cast hD
  have he : weightedLargeRelationBase s D = weightedLargeBase s D := rfl
  rw [he]
  calc
    ((N - C : ℕ) : ℝ) * 12 * weightedLargeBase s D ≤
        (D : ℝ) * 12 * Real.sqrt (weightedLargeBase s D) :=
      mul_le_mul (by linarith) hyy hy0 (by positivity)
    _ ≤ 1 / 2 := h

/-- `G_{N+s} ≤ (s + 1) (N + 1) φ^{-2} 2^{(s^2 + 1)/4} G_N(s)`. -/
theorem binaryGaussianSum_shift_le (s N : ℕ) :
    (binaryGaussianSum (N + s) : ℝ) ≤
      ((s : ℝ) + 1) * ((N : ℝ) + 1) * (eulerProduct⁻¹) ^ 2 *
        (2 : ℝ) ^ (((s : ℝ) ^ 2 + 1) / 4) * (OrderMoments.weightedGaussianSum s N : ℝ) := by
  have hφ := euler_positive
  have hφi : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr hφ.le
  have hu := OrderMoments.weightedGaussianSum_upper 0 (N + s)
  rw [OrderMoments.weightedGaussianSum_zero] at hu
  have hl := OrderMoments.weightedGaussianSum_lower s N
  set Y := (2 : ℝ) ^ (((N : ℝ) ^ 2 - 1) / 4 + (s : ℝ) * N / 2) with hY
  set Z := (2 : ℝ) ^ (((s : ℝ) ^ 2 + 1) / 4) with hZ
  set G := (OrderMoments.weightedGaussianSum s N : ℝ) with hGdef
  have hsplit : (2 : ℝ) ^ ((((N + s : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) ^ 2 / 4) = Y * Z := by
    rw [hY, hZ, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have hYG : Y ≤ eulerProduct⁻¹ * G :=
    calc
      Y = eulerProduct⁻¹ * (eulerProduct * Y) := by field_simp
      _ ≤ eulerProduct⁻¹ * G := mul_le_mul_of_nonneg_left hl hφi
  have hNs : ((N + s : ℕ) : ℝ) + 1 ≤ ((s : ℝ) + 1) * ((N : ℝ) + 1) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) N)]
  have hZ0 : 0 ≤ Z := by positivity
  have hY0 : 0 ≤ Y := by positivity
  calc
    (binaryGaussianSum (N + s) : ℝ) ≤ (((N + s : ℕ) : ℝ) + 1) * eulerProduct⁻¹ * (Y * Z) :=
      hu.trans_eq (by rw [hsplit])
    _ ≤ ((s : ℝ) + 1) * ((N : ℝ) + 1) * eulerProduct⁻¹ * ((eulerProduct⁻¹ * G) * Z) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hNs hφi) (mul_le_mul_of_nonneg_right hYG hZ0)
        (by positivity) (by positivity)
    _ = _ := by ring

/-- For large `N` and `1 ≤ C ≤ √N/4`, with `R = N - C` and `k` its shift,
`A (N + 1)^β 2^{C^2} 2^{2sC} c̃_R(s) tailProfileBound (R + s) (R + s) C k ≤ 2^{-N/8} B̃_s(2N)`. -/
theorem eventually_weightedTailProfile_le (s : ℕ) (A : ℝ) (hA : 0 < A) (β : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ C : ℕ, 1 ≤ C → (C : ℝ) ≤ Real.sqrt N / 4 →
      A * ((N : ℝ) + 1) ^ β * (2 : ℝ) ^ ((C : ℝ) ^ 2) * (2 : ℝ) ^ (2 * s * C) *
          (classCriticalCoefficient s (N - C) : ℝ) *
          tailProfileBound (N - C + s) (N - C + s) C (tailShift (N - C)) ≤
        (2 : ℝ) ^ (-(N : ℝ) / 8) * classBenchmark s (2 * N) := by
  have hφ := euler_positive
  have hφi : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr hφ.le
  set A' := A * tailProfileConstant * (((s : ℝ) + 1) ^ 4 * (eulerProduct⁻¹) ^ 2 *
    (2 : ℝ) ^ (((s : ℝ) ^ 2 + 1) / 4)) with hA'
  have hA'0 : 0 < A' := by
    have h1 := tailProfileConstant_pos
    have h2 : 0 < eulerProduct⁻¹ := inv_pos.mpr hφ
    positivity
  obtain ⟨K, hK, hpoly⟩ :=
    BinaryMixtureNumerics.polynomial_prefactor_le_rpow_log A' hA'0 (β + 4)
  filter_upwards [eventually_tailExponent_le K hK, eventually_ge_atTop (max 1 (16 * s ^ 2))]
    with N hn hN
  intro C hC1 hCs
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn0 : (0 : ℝ) ≤ N := by linarith
  have hsqrt : Real.sqrt (N : ℝ) ≤ N := by
    have hss := Real.mul_self_sqrt hn0
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith
  have hCn : C ≤ N := by
    have : (C : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hRC : N - C + C = N := Nat.sub_add_cancel hCn
  set R := N - C with hRdef
  set k := tailShift R with hkdef
  -- the coefficient
  have hshift : (classCriticalCoefficient s R : ℝ) ≤
      (N : ℝ) ^ C * classCriticalCoefficient s N := by
    have h := classCriticalCoefficient_shift_le s R C
    rw [hRC] at h
    exact_mod_cast h
  have hG : (0 : ℝ) < OrderMoments.weightedGaussianSum s N := by
    exact_mod_cast OrderMoments.weightedGaussianSum_pos s N
  have hGb : (0 : ℝ) < binaryGaussianSum (N + s) := by
    exact_mod_cast binaryGaussianSum_pos (N + s)
  set E := ((C : ℝ) + k + 7) ^ 2 / 3 - (N : ℝ) / 2 + 1 / 2 with hE
  -- the profile bound against `G_N(s)`
  have htpb : tailProfileBound (R + s) (R + s) C k ≤
      tailProfileConstant * (((N + s : ℕ) : ℝ) + 1) ^ 3 *
        (2 : ℝ) ^ (((C : ℝ) + k + 7) ^ 2 / 3 - ((N + s : ℕ) : ℝ) / 2 + 1 / 2) *
          (binaryGaussianSum (N + s) : ℝ) :=
    (div_le_iff₀ hGb).mp (tailProfileBound_div_le (R + s) C k (N + s) hC1 (by omega))
  have hE' : ((C : ℝ) + k + 7) ^ 2 / 3 - ((N + s : ℕ) : ℝ) / 2 + 1 / 2 ≤ E := by
    rw [hE]
    push_cast
    linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hpowE := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hE'
  have hGs := binaryGaussianSum_shift_le s N
  have hNs3 : (((N + s : ℕ) : ℝ) + 1) ^ 3 ≤ (((s : ℝ) + 1) * ((N : ℝ) + 1)) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hn0]
  have hT := tailProfileConstant_pos.le
  have htpb' : tailProfileBound (R + s) (R + s) C k ≤
      tailProfileConstant * (((s : ℝ) + 1) ^ 4 * (eulerProduct⁻¹) ^ 2 *
        (2 : ℝ) ^ (((s : ℝ) ^ 2 + 1) / 4)) * ((N : ℝ) + 1) ^ 4 * (2 : ℝ) ^ E *
        (OrderMoments.weightedGaussianSum s N : ℝ) :=
    calc
      _ ≤ _ := htpb
      _ ≤ tailProfileConstant * (((s : ℝ) + 1) * ((N : ℝ) + 1)) ^ 3 * (2 : ℝ) ^ E *
          (((s : ℝ) + 1) * ((N : ℝ) + 1) * (eulerProduct⁻¹) ^ 2 *
            (2 : ℝ) ^ (((s : ℝ) ^ 2 + 1) / 4) * (OrderMoments.weightedGaussianSum s N : ℝ)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hNs3 hT) hpowE (by positivity)
          (by positivity)) hGs hGb.le (by positivity)
      _ = _ := by ring
  have hc0 : (0 : ℝ) ≤ classCriticalCoefficient s N := by
    exact_mod_cast (classCriticalCoefficient_pos s N).le
  have htpb0 := tailProfileBound_nonneg (R + s) (R + s) C k
  have hbench : classBenchmark s (2 * N) =
      (OrderMoments.weightedGaussianSum s N : ℝ) * classCriticalCoefficient s N :=
    classBenchmark_even s N
  have hkb := tailShift_le (R := R) (n := N) (Nat.sub_le N C)
  have hexp := hn (C : ℝ) (k : ℝ) (Nat.cast_nonneg _) hCs (Nat.cast_nonneg _) hkb
  have hnC : (N : ℝ) ^ C ≤ (2 * (N : ℝ)) ^ C := pow_le_pow_left₀ hn0 (by linarith) C
  have hnatpow := BinaryMixtureNumerics.natpow_eq_two_rpow_log (2 * (N : ℝ)) (by linarith) C
  have h2sC : (2 : ℝ) ^ (2 * s * C) = (2 : ℝ) ^ (2 * (s : ℝ) * C) := by
    rw [← Real.rpow_natCast]
    push_cast
    ring_nf
  -- `2 s C ≤ N / 8`
  have hsC : 2 * (s : ℝ) * C ≤ (N : ℝ) / 8 := by
    have h16 : 16 * s ^ 2 ≤ N := (le_max_right _ _).trans hN
    have h16' : 16 * (s : ℝ) ^ 2 ≤ N := by exact_mod_cast h16
    have hss := Real.mul_self_sqrt hn0
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    have hS0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have h4s : 4 * (s : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by nlinarith only [h16'])
    nlinarith only [mul_le_mul h4s hCs hC0 hs0, hss]
  have hB0 : 0 ≤ (OrderMoments.weightedGaussianSum s N : ℝ) * classCriticalCoefficient s N :=
    mul_nonneg hG.le hc0
  calc
    A * ((N : ℝ) + 1) ^ β * (2 : ℝ) ^ ((C : ℝ) ^ 2) * (2 : ℝ) ^ (2 * s * C) *
          (classCriticalCoefficient s R : ℝ) * tailProfileBound (R + s) (R + s) C k
        ≤ A * ((N : ℝ) + 1) ^ β * (2 : ℝ) ^ ((C : ℝ) ^ 2) * (2 : ℝ) ^ (2 * s * C) *
          ((N : ℝ) ^ C * classCriticalCoefficient s N) *
          (tailProfileConstant * (((s : ℝ) + 1) ^ 4 * (eulerProduct⁻¹) ^ 2 *
            (2 : ℝ) ^ (((s : ℝ) ^ 2 + 1) / 4)) * ((N : ℝ) + 1) ^ 4 * (2 : ℝ) ^ E *
            (OrderMoments.weightedGaussianSum s N : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hshift (by positivity)) htpb' htpb0 (by positivity)
    _ = (A' * ((N : ℝ) + 1) ^ (β + 4)) * (N : ℝ) ^ C *
          ((2 : ℝ) ^ ((C : ℝ) ^ 2) * (2 : ℝ) ^ E) * (2 : ℝ) ^ (2 * s * C) *
          ((OrderMoments.weightedGaussianSum s N : ℝ) * classCriticalCoefficient s N) := by
      rw [hA']
      ring
    _ ≤ (2 : ℝ) ^ (K * Real.log ((N : ℝ) + 2)) * (2 * (N : ℝ)) ^ C *
          ((2 : ℝ) ^ ((C : ℝ) ^ 2) * (2 : ℝ) ^ E) * (2 : ℝ) ^ (2 * s * C) *
          ((OrderMoments.weightedGaussianSum s N : ℝ) * classCriticalCoefficient s N) := by
      apply mul_le_mul_of_nonneg_right _ hB0
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (hpoly N hN1) hnC (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((C : ℝ) ^ 2 + E + (C : ℝ) * Real.log (2 * (N : ℝ)) / Real.log 2 +
          K * Real.log ((N : ℝ) + 2)) * (2 : ℝ) ^ (2 * (s : ℝ) * C) *
          ((OrderMoments.weightedGaussianSum s N : ℝ) * classCriticalCoefficient s N) := by
      rw [hnatpow, h2sC, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 3
      ring
    _ ≤ (2 : ℝ) ^ (-(N : ℝ) / 4) * (2 : ℝ) ^ (2 * (s : ℝ) * C) *
          ((OrderMoments.weightedGaussianSum s N : ℝ) * classCriticalCoefficient s N) := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)
    _ ≤ (2 : ℝ) ^ (-(N : ℝ) / 8) *
          ((OrderMoments.weightedGaussianSum s N : ℝ) * classCriticalCoefficient s N) := by
      apply mul_le_mul_of_nonneg_right _ hB0
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [hbench]

/-! ### Small tails, weighted -/

/-- The subgroups with a small nonempty tail have class sum, weighted by `|H|^s`, at most
`2^{-N/8} B̃_s(2N)`. -/
theorem eventually_weightedSmallTail_classSum_le (s : ℕ) :
    ∀ᶠ N : ℕ in atTop, familyClassSum s {H | SmallTail N H} ≤
      (2 : ℝ) ^ (-(N : ℝ) / 8) * classBenchmark s (2 * N) := by
  filter_upwards [eventually_weightedTailProfile_le s 1 one_pos (Fintype.card TailAction + 3),
    eventually_weightedTailConditions s,
    eventually_ge_atTop (max 1 ⌈eulerProduct⁻¹⌉₊)] with N hN hcond hN1
  have hN1' : 1 ≤ N := (le_max_left _ _).trans hN1
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hφ : eulerProduct⁻¹ ≤ (N : ℝ) + 1 := by
    have h1 := Nat.le_ceil (eulerProduct⁻¹)
    have h2 : (⌈eulerProduct⁻¹⌉₊ : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN1
    linarith
  have hsqrt : Real.sqrt (N : ℝ) ≤ N := by
    have hss := Real.mul_self_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith
  have hCN (C : ℕ) (hC : (C : ℝ) ≤ Real.sqrt N / 4) : 4 * (C : ℝ) ≤ N := by linarith
  haveI := finite_subgroup_perm (X := Fin (2 * N))
  let Cs := (Finset.Icc 1 N).filter fun C : ℕ ↦ (C : ℝ) ≤ Real.sqrt N / 4
  have hmemCs (C : ℕ) : C ∈ Cs ↔ 1 ≤ C ∧ (C : ℝ) ≤ Real.sqrt N / 4 := by
    simp only [Cs, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · exact fun h ↦ ⟨h.1.1, h.2⟩
    · intro h
      have h4 := hCN C h.2
      have hC : C ≤ N := by
        have : (C : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) C]
        exact_mod_cast this
      exact ⟨⟨h.1, hC⟩, h.2⟩
  let I := Cs.sigma fun C ↦ criticalProfiles (N - C) ×ˢ tailProfiles C
  have hmemI (C : ℕ) (p : CriticalProfile) (m : TailAction → ℕ) :
      (⟨C, p, m⟩ : Σ _ : ℕ, CriticalProfile × (TailAction → ℕ)) ∈ I ↔
        (1 ≤ C ∧ (C : ℝ) ≤ Real.sqrt N / 4) ∧ p ∈ criticalProfiles (N - C) ∧
          m ∈ tailProfiles C := by
    simp only [I, Finset.mem_sigma, Finset.mem_product, hmemCs]
  let A : I → Set (SubgroupConjClasses (Fin (2 * N))) := fun q ↦
    profileClasses q.1.2.1 q.1.2.2 (Fin (2 * N))
  -- every class met by a small tail is met by one of the profile families
  have hmem : ∀ q : I, ∀ c ∈ A q, c ∈ familyClasses (SmallTail N) := by
    rintro ⟨⟨C, p, m⟩, hq⟩ c ⟨H, rfl⟩
    obtain ⟨⟨hC1, hCs⟩, hp, hm⟩ := (hmemI C p m).mp hq
    obtain ⟨e, he⟩ := AssembledOrbitProfileOn.full (fun K hK ↦ hK.1) H
    exact ⟨H.val, ⟨C, hC1, hCs, p, hp, m, hm, e, he⟩, rfl⟩
  let f : (Σ q : I, A q) → familyClasses (SmallTail N) := fun x ↦ ⟨x.2.1, hmem x.1 x.2.1 x.2.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨c, H, ⟨C, hC1, hCs, p, hp, m, hm, e, hfull⟩, rfl⟩
    have hq := (hmemI C p m).mpr ⟨⟨hC1, hCs⟩, hp, hm⟩
    obtain ⟨e', K, hK, hH⟩ := ((assembledFullOrbitProfileEquiv (X := Fin (2 * N))
      (m := BinaryCarrierMixedProfile.multiplicity p m) mixedAction).symm ⟨H, e, hfull⟩).property
    exact ⟨⟨⟨⟨C, p, m⟩, hq⟩, subgroupConjClass H, ⟨H, e', K, ⟨hK, trivial⟩, hH⟩, rfl⟩, rfl⟩
  have hcover : ∑ᶠ c : familyClasses (SmallTail N), (Nat.card c.1.out : ℝ) ^ s ≤
      ∑ q : I, ∑ᶠ c : A q, (Nat.card c.1.out : ℝ) ^ s := by
    refine (OrderMoments.finsum_le_of_surjective hf
      (w := fun x : (Σ q : I, A q) ↦ (Nat.card x.2.1.out : ℝ) ^ s)
      (fun _ ↦ by positivity) fun _ ↦ le_rfl).trans (le_of_eq ?_)
    rw [OrderMoments.finsum_sigma_eq, finsum_eq_sum_of_fintype]
  -- the bound of one profile
  let bound : (Σ _ : ℕ, CriticalProfile × (TailAction → ℕ)) → ℝ := fun x ↦
    (x.2.1.classWeight : ℝ) * ((2 : ℝ) ^ x.2.1.kernelRank * ((2 ^ (2 * x.1) : ℕ) : ℝ)) ^ s *
      Nat.card (Family (tailWord x.2.2 (tailOccurrences x.2.2))) *
      tailProfileBound (x.2.1.rank + s) (Fintype.card (CriticalProfileNonabelianIndex x.2.1)) x.1
        (tailShift (N - x.1))
  have hprofile : ∀ q : I, ∑ᶠ c : A q, (Nat.card c.1.out : ℝ) ^ s ≤ bound q.1 := by
    rintro ⟨⟨C, p, m⟩, hq⟩
    obtain ⟨⟨hC1, hCs⟩, hp, hm⟩ := (hmemI C p m).mp hq
    rw [mem_criticalProfiles] at hp
    obtain ⟨h2, ht, hsm⟩ := hcond C hCs
    exact weightedProfileClasses_le s (Fin (2 * N)) C (tailShift (N - C)) p m hm hC1 (hp ▸ h2)
      (hp ▸ ht) (by rw [hp]; exact hsm) (by rw [hp]; exact tailShift_spec (N - C))
  -- the sum over one tail size
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hC : ∀ C ∈ Cs, ∑ y ∈ criticalProfiles (N - C) ×ˢ tailProfiles C, bound ⟨C, y⟩ ≤
      (2 : ℝ) ^ (-(N : ℝ) / 8) * classBenchmark s (2 * N) / ((N : ℝ) + 1) := by
    intro C hCmem
    obtain ⟨hC1, hCs⟩ := (hmemCs C).mp hCmem
    have h4 := hCN C hCs
    rw [Finset.sum_product]
    have hinner : ∀ p ∈ criticalProfiles (N - C), ∑ m ∈ tailProfiles C, bound ⟨C, p, m⟩ =
        (p.classWeight : ℝ) * ((2 : ℝ) ^ p.kernelRank * ((2 ^ (2 * C) : ℕ) : ℝ)) ^ s *
          tailCount C *
          tailProfileBound (p.rank + s) (Fintype.card (CriticalProfileNonabelianIndex p)) C
            (tailShift (N - C)) := by
      intro p _
      simp only [bound, tailCount, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl hinner]
    have h2C : ((2 * C + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) C]
    have h2C0 : (0 : ℝ) ≤ ((2 * C + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have he : 0 ≤ eulerProduct⁻¹ := inv_nonneg.mpr euler_positive.le
    have hTC : tailCount C ≤
        ((N : ℝ) + 1) ^ (Fintype.card TailAction + 2) * (2 : ℝ) ^ ((C : ℝ) ^ 2) := by
      refine (tailCount_le C).trans ?_
      have hpow := pow_le_pow_left₀ h2C0 h2C (Fintype.card TailAction + 1)
      calc ((2 * C + 1 : ℕ) : ℝ) ^ (Fintype.card TailAction + 1) * eulerProduct⁻¹ *
            (2 : ℝ) ^ ((C : ℝ) ^ 2)
          ≤ ((N : ℝ) + 1) ^ (Fintype.card TailAction + 1) * ((N : ℝ) + 1) *
            (2 : ℝ) ^ ((C : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hpow hφ he (by positivity)) (by positivity)
        _ = ((N : ℝ) + 1) ^ (Fintype.card TailAction + 2) * (2 : ℝ) ^ ((C : ℝ) ^ 2) := by ring
    set X := (2 : ℝ) ^ (2 * s * C) *
      (((N : ℝ) + 1) ^ (Fintype.card TailAction + 2) * (2 : ℝ) ^ ((C : ℝ) ^ 2)) *
        tailProfileBound (N - C + s) (N - C + s) C (tailShift (N - C)) with hX
    have hpbound : ∀ p ∈ criticalProfiles (N - C),
        (p.classWeight : ℝ) * ((2 : ℝ) ^ p.kernelRank * ((2 ^ (2 * C) : ℕ) : ℝ)) ^ s *
          tailCount C *
          tailProfileBound (p.rank + s) (Fintype.card (CriticalProfileNonabelianIndex p)) C
            (tailShift (N - C)) ≤
        X * ((p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank)) := by
      intro p hp
      have hr : p.rank = N - C := (mem_criticalProfiles _ p).mp hp
      have hc : Fintype.card (CriticalProfileNonabelianIndex p) ≤ N - C + s := by
        have h := terminalCritical_two_card_le_rank p.abelianRank
          (criticalProfileNonabelianChoice p)
        rw [criticalProfile_product_rank, hr] at h
        omega
      have hw : (0 : ℝ) ≤ p.classWeight := by
        have : (0 : ℚ) ≤ p.classWeight := by
          unfold CriticalProfile.classWeight
          positivity
        exact_mod_cast this
      have hpow : ((2 : ℝ) ^ p.kernelRank * ((2 ^ (2 * C) : ℕ) : ℝ)) ^ s =
          (2 : ℝ) ^ (s * p.kernelRank) * (2 : ℝ) ^ (2 * s * C) := by
        push_cast
        rw [mul_pow, ← pow_mul, ← pow_mul]
        ring
      rw [hpow, hr]
      have hmono := tailProfileBound_mono_count (N - C + s) C (tailShift (N - C)) hc
      have htb0 := tailProfileBound_nonneg (N - C + s)
        (Fintype.card (CriticalProfileNonabelianIndex p)) C (tailShift (N - C))
      have htc0 := tailCount_nonneg C
      calc
        _ ≤ (p.classWeight : ℝ) * ((2 : ℝ) ^ (s * p.kernelRank) * (2 : ℝ) ^ (2 * s * C)) *
              (((N : ℝ) + 1) ^ (Fintype.card TailAction + 2) * (2 : ℝ) ^ ((C : ℝ) ^ 2)) *
              tailProfileBound (N - C + s) (N - C + s) C (tailShift (N - C)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTC (by positivity)) hmono htb0
            (by positivity)
        _ = _ := by rw [hX]; ring
    rw [le_div_iff₀ hpos]
    calc
      (∑ p ∈ criticalProfiles (N - C),
          (p.classWeight : ℝ) * ((2 : ℝ) ^ p.kernelRank * ((2 ^ (2 * C) : ℕ) : ℝ)) ^ s *
            tailCount C *
            tailProfileBound (p.rank + s) (Fintype.card (CriticalProfileNonabelianIndex p)) C
              (tailShift (N - C))) * ((N : ℝ) + 1)
          ≤ (∑ p ∈ criticalProfiles (N - C),
              X * ((p.classWeight : ℝ) * (2 : ℝ) ^ (s * p.kernelRank))) * ((N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum hpbound) hpos.le
      _ = 1 * ((N : ℝ) + 1) ^ (Fintype.card TailAction + 3) * (2 : ℝ) ^ ((C : ℝ) ^ 2) *
            (2 : ℝ) ^ (2 * s * C) * (classCriticalCoefficient s (N - C) : ℝ) *
            tailProfileBound (N - C + s) (N - C + s) C (tailShift (N - C)) := by
        rw [← Finset.mul_sum, sum_classWeight_mul_two_pow, hX]
        ring
      _ ≤ _ := hN C hC1 hCs
  -- assembly
  calc
    familyClassSum s {H | SmallTail N H}
        ≤ ∑ᶠ c : familyClasses (SmallTail N), (Nat.card c.1.out : ℝ) ^ s :=
      familyClassSum_le_sum_classes s (SmallTail N)
    _ ≤ ∑ q : I, ∑ᶠ c : A q, (Nat.card c.1.out : ℝ) ^ s := hcover
    _ ≤ ∑ q : I, bound q.1 := Finset.sum_le_sum fun q _ ↦ hprofile q
    _ = ∑ x ∈ I, bound x := Finset.sum_coe_sort I bound
    _ = ∑ C ∈ Cs, ∑ y ∈ criticalProfiles (N - C) ×ˢ tailProfiles C, bound ⟨C, y⟩ :=
      Finset.sum_sigma _ _ _
    _ ≤ ∑ _C ∈ Cs, (2 : ℝ) ^ (-(N : ℝ) / 8) * classBenchmark s (2 * N) / ((N : ℝ) + 1) :=
      Finset.sum_le_sum hC
    _ = (Cs.card : ℝ) *
          ((2 : ℝ) ^ (-(N : ℝ) / 8) * classBenchmark s (2 * N) / ((N : ℝ) + 1)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) *
          ((2 : ℝ) ^ (-(N : ℝ) / 8) * classBenchmark s (2 * N) / ((N : ℝ) + 1)) := by
      have hcard : Cs.card ≤ N := (Finset.card_filter_le _ _).trans (by simp)
      have hcard' : (Cs.card : ℝ) ≤ (N : ℝ) + 1 := by
        have : (Cs.card : ℝ) ≤ N := by exact_mod_cast hcard
        linarith
      exact mul_le_mul_of_nonneg_right hcard'
        (div_nonneg (mul_nonneg (by positivity) (classBenchmark_pos s _).le) hpos.le)
    _ = (2 : ℝ) ^ (-(N : ℝ) / 8) * classBenchmark s (2 * N) := by
      field_simp

end S16SmallTail

end SymmetricSubgroupAsymptotics
