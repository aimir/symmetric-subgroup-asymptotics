module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CanonicalProfileClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalSymmetries
public import SymmetricSubgroupAsymptotics.Counting.CriticalCanonicalProfiles

@[expose] public section

/-!
# Classes of canonical critical subgroups of one profile

For a critical profile `p`, the canonical full subgroups of the generic theory are those of
`CriticalCanonicalModelSubgroups` (`profileCanonicalSubgroups_card_eq`). The symmetries with
identity linear map number `∏ |U_x|` (`card_identitySymmetries`), so their proportion of the
profile symmetries is the class weight `1/(c2! 6^{v4} v4! d8! 12^{e8} e8!)`
(`identitySymmetries_div_card`).

So the classes of canonical subgroups of `p`, divided by the class weight, differ from the number
of canonical subgroups by at most `2 B t^{1/2} 2^{R^2/4}`, where `R` is the rank, `B` the rigidity
base and `t = B 2^{-R/16}`, once `12 R t^{1/4} ≤ 1/2` (`criticalCanonicalClasses_sub_le`).
-/

set_option autoImplicit false
noncomputable section

namespace SymmetricSubgroupAsymptotics

local instance criticalCanonicalClassesPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open Module MulAction

/-- The class weight of a critical profile. -/
def CriticalProfile.classWeight (p : CriticalProfile) : ℚ :=
  1 / ((Nat.factorial p.c2 : ℚ) * 6 ^ p.v4 * (Nat.factorial p.v4 : ℚ) *
    (Nat.factorial p.d8 : ℚ) * 12 ^ p.e8 * (Nat.factorial p.e8 : ℚ))

private theorem criticalKind_univ' : (Finset.univ : Finset CriticalActionKind) =
    {.c2, .v4, .d8, .e8} := by decide

/-- The binary quotient space of a critical profile has dimension the rank. -/
theorem criticalProfileSpace_finrank (p : CriticalProfile) :
    finrank (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients) = p.rank := by
  simp only [ProfileSpace, Module.finrank_pi_fintype, Module.finrank_pi, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, criticalKind_univ']
  simp [CriticalProfile.multiplicity, criticalBinaryQuotients, criticalLocalRank,
    CriticalProfile.rank]
  ring

/-- The canonical subgroups of the generic theory are the canonical critical model subgroups. -/
theorem profileCanonical_iff_critical (p : CriticalProfile) (H : CriticalModelSubgroups p) :
    ProfileCanonical criticalBinaryQuotients H.1 ↔ CriticalModelIsCanonical p H := by
  rw [criticalModelIsCanonical_iff_occurrences]
  set e := criticalProfileOccurrenceEquiv p
  have hker : (criticalOccurrenceProductQuotient p).ker =
      (profileQuotient (m := p.multiplicity) criticalBinaryQuotients).ker.map e.toMonoidHom := by
    ext z
    rw [criticalOccurrenceProductQuotient, productBinaryQuotient_mem_ker]
    constructor
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      apply Multiplicative.toAdd.injective
      funext i j
      have h := hz ⟨i, j⟩
      rw [MonoidHom.mem_ker] at h
      change Multiplicative.toAdd (criticalBinaryQuotients.quotient i (z ⟨i, j⟩)) = 0
      have h' : criticalBinaryQuotients.quotient i (z ⟨i, j⟩) = 1 := h
      rw [h']
      rfl
    · rintro ⟨y, hy, rfl⟩ x
      rw [SetLike.mem_coe, MonoidHom.mem_ker] at hy
      rw [MonoidHom.mem_ker]
      have h := congrFun (congrFun (congrArg Multiplicative.toAdd hy) x.1) x.2
      exact Multiplicative.toAdd.injective h
  rw [hker]
  change _ ↔ (profileQuotient criticalBinaryQuotients).ker.map e.toMonoidHom ≤
    (H.1.comap (orbitProfileProductAction p.multiplicity criticalActionSubgroup)).map e.toMonoidHom
  rw [Subgroup.map_le_map_iff_of_injective e.injective]
  rfl

theorem profileCanonicalSubgroups_card_eq (p : CriticalProfile) :
    Nat.card (ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients) =
      Nat.card (CriticalCanonicalModelSubgroups p) :=
  Nat.card_congr
    { toFun := fun K ↦ ⟨⟨K.1, K.2.1⟩, (profileCanonical_iff_critical p ⟨K.1, K.2.1⟩).mp K.2.2⟩
      invFun := fun H ↦ ⟨H.1.1, H.1.2, (profileCanonical_iff_critical p H.1).mpr H.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The symmetries with identity linear map are the products of local group elements. -/
theorem card_identityCoordinates (p : CriticalProfile) :
    Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup //
      profileLinear criticalBinaryQuotients c = LinearMap.id} =
      ∏ x : ProfileOccurrence p.multiplicity, criticalActionOrder x.1 := by
  classical
  apply le_antisymm
  · have hsub : Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} ≤
        Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileSupport criticalBinaryQuotients c ⊆ ∅} := by
      refine Nat.card_le_card_of_injective (fun c ↦ ⟨c.1, ?_⟩)
        fun c c' h ↦ by
          have h' := congrArg Subtype.val h
          exact Subtype.ext h'
      have h := card_profileSupport_le_two_mul_rank criticalBinaryQuotients
        criticalBinaryQuotients_rank_pos c.1
      have htop : profileFixedSpace criticalBinaryQuotients c.1 = ⊤ := by
        rw [eq_top_iff]
        intro v _
        rw [mem_profileFixedSpace, c.2, LinearMap.id_apply]
      rw [htop, finrank_top, Nat.sub_self, mul_zero, Nat.le_zero, Finset.card_eq_zero] at h
      rw [h]
    refine hsub.trans ((card_support_subset_le_prod criticalBinaryQuotients ∅).trans ?_)
    rw [Finset.card_empty, Nat.factorial_zero, one_mul]
    have h0 : ∏ x : (∅ : Finset (ProfileOccurrence p.multiplicity)),
        Nat.card (Subgroup.normalizer (criticalActionSubgroup x.1.1 :
          Set (Equiv.Perm (criticalActionPoints x.1.1)))) = 1 :=
      Finset.prod_of_isEmpty _
    rw [h0, one_mul]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun x ↦ Finset.notMem_empty x))
      (fun x : {x : ProfileOccurrence p.multiplicity //
          x ∉ (∅ : Finset (ProfileOccurrence p.multiplicity))} ↦
        Nat.card (LocalKernel criticalBinaryQuotients x.1.1))
      (fun x : ProfileOccurrence p.multiplicity ↦ criticalActionOrder x.1)
      (fun x ↦ criticalLocalKernel_card x.1.1)).le
  · calc
      _ = ∏ x : ProfileOccurrence p.multiplicity,
          Nat.card (LocalKernel criticalBinaryQuotients x.1) :=
        Finset.prod_congr rfl fun x _ ↦ (criticalLocalKernel_card x.1).symm
      _ ≤ _ := prod_localKernel_le criticalBinaryQuotients

/-- The proportion of symmetries with identity linear map is the class weight. -/
theorem identityCoordinates_div_card (p : CriticalProfile) :
    (Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity criticalActionSubgroup //
      profileLinear criticalBinaryQuotients c = LinearMap.id} : ℚ) /
        Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) =
      p.classWeight := by
  rw [card_identityCoordinates, orbitProfileSymmetries_card]
  simp only [criticalAction_normalizer_card, Fintype.prod_sigma, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, criticalKind_univ']
  simp [CriticalProfile.multiplicity, criticalActionOrder, criticalActionNormalizerOrder,
    CriticalProfile.classWeight]
  have h1 : (24 : ℚ) ^ p.v4 = 4 ^ p.v4 * 6 ^ p.v4 := by rw [← mul_pow]; norm_num
  have h2 : (384 : ℚ) ^ p.e8 = 32 ^ p.e8 * 12 ^ p.e8 := by rw [← mul_pow]; norm_num
  rw [h1, h2]
  field_simp

/-- The classes of canonical subgroups of a critical profile, divided by the class weight, differ
from the canonical subgroups by the invariant subspaces of the nonidentity symmetries. -/
theorem criticalCanonicalClasses_sub_le (p : CriticalProfile)
    (ht : rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16) ≤ 1)
    (hsmall : (p.rank : ℝ) * 12 *
      (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 4) ≤ 1 / 2) :
    letI := profileCanonicalAction (m := p.multiplicity) criticalBinaryQuotients
    |(Nat.card (orbitRel.Quotient
        (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
        (ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients)) : ℝ) -
      (p.classWeight : ℝ) * Nat.card (CriticalCanonicalModelSubgroups p)| ≤
      (p.classWeight : ℝ) * (2 * rigidityBase p.rank *
        (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2) *
        (2 : ℝ) ^ ((p.rank : ℝ) ^ 2 / 4)) := by
  classical
  letI := profileCanonicalAction (m := p.multiplicity) criticalBinaryQuotients
  set e := orbitProfileSymmetriesEquiv criticalActionPoints p.multiplicity criticalActionSubgroup
  haveI : Fintype (OrbitProfileCoordinates criticalActionPoints p.multiplicity
    criticalActionSubgroup) := Fintype.ofFinite _
  haveI : Fintype (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) := Fintype.ofFinite _
  obtain ⟨hlow, hup⟩ := profileCanonical_orbits_bounds (m := p.multiplicity) criticalBinaryQuotients
  rw [finsum_eq_sum_of_fintype] at hup
  -- Identity symmetries and coordinates.
  have hT : Nat.card {w : (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) // profileSymmetryLinear criticalBinaryQuotients w = LinearMap.id} =
      Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} :=
    Nat.card_congr (e.symm.subtypeEquiv fun w ↦ Iff.rfl)
  have hsum : ∑ w : {w : (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) // profileSymmetryLinear criticalBinaryQuotients w ≠ LinearMap.id},
        (Nat.card (InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w.1)) : ℝ) =
      ∑ c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
        criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id},
        (Nat.card (InvariantSubspaces (profileLinear criticalBinaryQuotients c.1)) : ℝ) :=
    Fintype.sum_equiv (e.symm.subtypeEquiv
        (p := fun w ↦ profileSymmetryLinear criticalBinaryQuotients w ≠ LinearMap.id)
        (q := fun c ↦ profileLinear criticalBinaryQuotients c ≠ LinearMap.id) fun w ↦ Iff.rfl)
      (fun w : {w : (orbitProfileSymmetries criticalActionPoints p.multiplicity
          criticalActionSubgroup) // profileSymmetryLinear criticalBinaryQuotients w ≠ LinearMap.id} ↦
        (Nat.card (InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w.1)) : ℝ))
      (fun c : {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
          criticalActionSubgroup // profileLinear criticalBinaryQuotients c ≠ LinearMap.id} ↦
        (Nat.card (InvariantSubspaces (profileLinear criticalBinaryQuotients c.1)) : ℝ))
      fun w ↦ rfl
  have hR := criticalProfileSpace_finrank p
  have hM : (Fintype.card (ProfileOccurrence p.multiplicity) : ℝ) ≤ p.rank := by
    exact_mod_cast criticalOccurrence_card_le_rank p
  have hrig := sum_invariantSubspaces_le criticalBinaryQuotients criticalBinaryQuotients_rank_pos 12
    criticalNormalizer_card_le (by rw [hR]; exact ht)
    (by
      rw [hR]
      refine le_trans ?_ hsmall
      gcongr
      all_goals first
        | exact Real.rpow_nonneg (mul_nonneg (le_trans zero_le_one (one_le_rigidityBase _))
            (Real.rpow_nonneg (by norm_num) _)) _
        | norm_num)
  rw [hR] at hrig
  have hKL : (∏ x : ProfileOccurrence p.multiplicity,
      (Nat.card (LocalKernel criticalBinaryQuotients x.1) : ℝ)) = Nat.card {c : OrbitProfileCoordinates
        criticalActionPoints p.multiplicity criticalActionSubgroup //
          profileLinear criticalBinaryQuotients c = LinearMap.id} := by
    rw [card_identityCoordinates]
    push_cast
    exact Finset.prod_congr rfl fun x _ ↦ by rw [criticalLocalKernel_card]
  rw [hKL] at hrig
  set T : ℝ := ((Nat.card {c : OrbitProfileCoordinates criticalActionPoints p.multiplicity
    criticalActionSubgroup // profileLinear criticalBinaryQuotients c = LinearMap.id} : ℕ) : ℝ)
  set O : ℝ := ((Nat.card (orbitRel.Quotient
    (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup)
    (ProfileCanonicalSubgroups (m := p.multiplicity) criticalBinaryQuotients)) : ℕ) : ℝ)
  set C : ℝ := ((Nat.card (CriticalCanonicalModelSubgroups p) : ℕ) : ℝ)
  set N : ℝ := ((Nat.card (orbitProfileSymmetries criticalActionPoints p.multiplicity
    criticalActionSubgroup) : ℕ) : ℝ)
  set E : ℝ := 2 * rigidityBase p.rank *
    (rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16)) ^ ((1 : ℝ) / 2) *
      (2 : ℝ) ^ ((p.rank : ℝ) ^ 2 / 4)
  have hN : 0 < N := by
    simp only [N]
    exact_mod_cast Nat.card_pos
  have hcan := profileCanonicalSubgroups_card_eq p
  have hlow' : C * T ≤ O * N := by
    have h := hlow
    rw [hT, hcan] at h
    simp only [C, T, O, N]
    exact_mod_cast h
  have hup' : O * N ≤ C * T + E * T := by
    have h : (O * N : ℝ) ≤ C * T + ∑ w : {w : (orbitProfileSymmetries criticalActionPoints p.multiplicity criticalActionSubgroup) // profileSymmetryLinear criticalBinaryQuotients w ≠ LinearMap.id},
        (Nat.card (InvariantSubspaces (profileSymmetryLinear criticalBinaryQuotients w.1)) : ℝ) := by
      have h' := hup
      rw [hT, hcan] at h'
      simp only [C, T, O, N]
      exact_mod_cast h'
    rw [hsum] at h
    linarith [hrig]
  have hw : (p.classWeight : ℝ) = T / N := by
    simp only [T, N]
    rw [← identityCoordinates_div_card p, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  have hB : 0 ≤ rigidityBase p.rank := le_trans zero_le_one (one_le_rigidityBase _)
  have hE0 : 0 ≤ E := by
    simp only [E]
    have ht0 : 0 ≤ rigidityBase p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 16) :=
      mul_nonneg hB (Real.rpow_nonneg (by norm_num) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) (Real.rpow_nonneg ht0 _))
      (Real.rpow_nonneg (by norm_num) _)
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have h1 : T / N * C ≤ O := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    linarith
  have h2 : O ≤ T / N * C + T / N * E := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hN]
    linarith
  have h3 : 0 ≤ T / N * E := mul_nonneg (div_nonneg hT0 hN.le) hE0
  rw [hw, abs_le]
  constructor <;> linarith

end SymmetricSubgroupAsymptotics
