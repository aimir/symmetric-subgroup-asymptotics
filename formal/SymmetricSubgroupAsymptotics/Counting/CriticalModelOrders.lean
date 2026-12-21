module

public import SymmetricSubgroupAsymptotics.Counting.CriticalCanonicalProfiles
public import SymmetricSubgroupAsymptotics.Counting.CriticalProfileMoments
public import SymmetricSubgroupAsymptotics.Analysis.GaussianCount

@[expose] public section

/-!
# The orders of the critical model subgroups

Let `p` be a critical profile of rank `r`, and put `t = d8 + e8` (`p.kernelRank`). A canonical
model subgroup of `p` is the preimage of a subspace `W` of `F_2^r`, and its order is
`2^{t + dim W}` (`canonicalLift_card`, `criticalOccurrenceProduct_card`). Hence the sum of a
function `g` of the order over the model subgroups of `p` is `∑_k [r, k] g(2^{t+k})`, up to the
noncanonical model subgroups and the subspaces whose preimage is not full
(`criticalModel_orderSum_error`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

/-- A surjection multiplies the order of a preimage by the order of its kernel. -/
theorem card_comap_mul_card {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) (J : Subgroup Q) :
    Nat.card (J.comap f) * Nat.card Q = Nat.card G * Nat.card J := by
  have h1 := Subgroup.card_mul_index (J.comap f)
  have h2 := Subgroup.card_mul_index J
  rw [Subgroup.index_comap_of_surjective J hf] at h1
  rw [← h1, ← h2]
  ring

theorem card_multiplicative_binary (r : ℕ) :
    Nat.card (Multiplicative (Fin r → ZMod 2)) = 2 ^ r := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem card_submodule_toSubgroup {r : ℕ} (U : Submodule (ZMod 2) (Fin r → ZMod 2)) :
    Nat.card U.toAddSubgroup.toSubgroup = 2 ^ Module.finrank (ZMod 2) U := by
  have h : Nat.card U.toAddSubgroup.toSubgroup = Nat.card U :=
    Nat.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd (fun _ ↦ Iff.rfl))
  rw [h, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- The preimage of a subspace `U` under a surjection onto `F_2^r` has order
`|G| 2^{dim U} / 2^r`. -/
theorem canonicalLift_card {G : Type*} [Group G] {r : ℕ}
    (π : G →* Multiplicative (Fin r → ZMod 2)) (hπ : Function.Surjective π)
    (U : Submodule (ZMod 2) (Fin r → ZMod 2)) :
    Nat.card (canonicalLift π U) * 2 ^ r = Nat.card G * 2 ^ Module.finrank (ZMod 2) U := by
  rw [← card_multiplicative_binary r, ← card_submodule_toSubgroup U]
  exact card_comap_mul_card hπ U.toAddSubgroup.toSubgroup

private theorem criticalKind_univ : (Finset.univ : Finset CriticalActionKind) =
    {.c2, .v4, .d8, .e8} := by decide

/-- The product of the orbit actions of a profile of rank `r` has order `2^{r + t}`. -/
theorem criticalOccurrenceProduct_card (p : CriticalProfile) :
    Nat.card (∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) =
      2 ^ (p.rank + p.kernelRank) := by
  rw [Nat.card_pi]
  simp only [CriticalOccurrenceGroup, criticalAction_group_card, Fintype.prod_sigma,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, criticalKind_univ]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton, CriticalProfile.multiplicity, criticalActionOrder]
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, show (8 : ℕ) = 2 ^ 3 by norm_num,
    show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
    ← pow_add]
  congr 1
  simp only [CriticalProfile.rank, CriticalProfile.kernelRank]
  ring

theorem orbitProfilePoints_card_critical (p : CriticalProfile) :
    Nat.card (OrbitProfilePoints criticalActionPoints p.multiplicity) = 2 * p.rank := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact p.physical_degree

/-- Every critical model subgroup of a profile of rank `r` has order at most `(2r)!`. -/
theorem criticalModel_card_le (p : CriticalProfile)
    (K : Subgroup (Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity))) :
    Nat.card K ≤ (2 * p.rank).factorial := by
  calc Nat.card K ≤ Nat.card (Equiv.Perm (OrbitProfilePoints criticalActionPoints
        p.multiplicity)) := Subgroup.card_le_card_group K
    _ = _ := by rw [Nat.card_perm, orbitProfilePoints_card_critical]

theorem criticalOccurrenceProduct_card_le (p : CriticalProfile) :
    Nat.card (∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) ≤
      (2 * p.rank).factorial := by
  calc Nat.card (∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x)
      = Nat.card (OrbitProfileProductGroup p.multiplicity criticalActionSubgroup) :=
        (Nat.card_congr (criticalProfileOccurrenceEquiv p).toEquiv).symm
    _ ≤ Nat.card (Equiv.Perm (OrbitProfilePoints criticalActionPoints p.multiplicity)) :=
        Nat.card_le_card_of_injective _
          (orbitProfileProductAction_injective p.multiplicity criticalActionSubgroup)
    _ = _ := by rw [Nat.card_perm, orbitProfilePoints_card_critical]

/-- Transport to the product of the orbit actions keeps the order of a model subgroup. -/
theorem criticalModelSubgroupsEquivOccurrences_card (p : CriticalProfile)
    (K : CriticalModelSubgroups p) :
    Nat.card (criticalModelSubgroupsEquivOccurrences p K).1 = Nat.card K.1 := by
  change Nat.card ((K.1.comap (orbitProfileProductAction p.multiplicity
    criticalActionSubgroup)).map (criticalProfileOccurrenceEquiv p).toMonoidHom) = _
  rw [Subgroup.card_map_of_injective (criticalProfileOccurrenceEquiv p).injective]
  have hK := orbitProfileFull_le_product_range K.2
  conv_rhs => rw [← Subgroup.map_comap_eq_self hK]
  rw [Subgroup.card_map_of_injective
    (orbitProfileProductAction_injective p.multiplicity criticalActionSubgroup)]

/-- The canonical model subgroup over a subspace `U` has order `2^{t + dim U}`. -/
theorem criticalCanonicalLift_card (p : CriticalProfile)
    (U : Submodule (ZMod 2) (Fin p.rank → ZMod 2)) :
    Nat.card (canonicalLift (criticalOccurrenceProductQuotient p) U) =
      2 ^ (p.kernelRank + Module.finrank (ZMod 2) U) := by
  have hπ : Function.Surjective (criticalOccurrenceProductQuotient p) :=
    productBinaryQuotient_surjective _ _ _ _ (criticalOccurrenceQuotient_surjective p)
  have h := canonicalLift_card _ hπ U
  rw [criticalOccurrenceProduct_card] at h
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 2) p.rank)
  rw [h, ← pow_add, ← pow_add]
  congr 1
  ring

/-- The subspaces of `F_2^r`, counted by dimension. -/
theorem finsum_submodule_finrank (r : ℕ) (f : ℕ → ℝ) :
    ∑ᶠ U : Submodule (ZMod 2) (Fin r → ZMod 2), f (Module.finrank (ZMod 2) U) =
      ∑ k ∈ Finset.range (r + 1), (binaryGaussianCoefficient r k : ℝ) * f k := by
  classical
  haveI : Fintype (Submodule (ZMod 2) (Fin r → ZMod 2)) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hmaps : ∀ U ∈ (Finset.univ : Finset (Submodule (ZMod 2) (Fin r → ZMod 2))),
      Module.finrank (ZMod 2) U ∈ Finset.range (r + 1) := by
    intro U _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) (Fin r → ZMod 2) :=
          Submodule.finrank_le U
      _ = r := by simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcount := binary_rank_count_eq r k hk'
  rw [Finset.sum_congr rfl (fun U hU ↦ by rw [(Finset.mem_filter.mp hU).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact_mod_cast hcount

/-- The sum of a function of the order over the model subgroups of a profile of rank `r` is
`∑_k [r, k] g(2^{t+k})`, up to the noncanonical model subgroups and the subspaces whose canonical
model subgroup is not full. -/
theorem criticalModel_orderSum_error (p : CriticalProfile) (g : ℕ → ℝ) (B : ℝ)
    (hB : ∀ N : ℕ, 1 ≤ N → N ≤ (2 * p.rank).factorial → |g N| ≤ B) :
    |(∑ᶠ K : CriticalModelSubgroups p, g (Nat.card K.1)) -
        ∑ k ∈ Finset.range (p.rank + 1),
          (binaryGaussianCoefficient p.rank k : ℝ) * g (2 ^ (p.kernelRank + k))| ≤
      B * ((Nat.card (CriticalNoncanonicalModelSubgroups p) : ℝ) +
        ((binarySubspaceCount p.rank : ℝ) -
          Nat.card (CriticalCanonicalModelSubgroups p))) := by
  classical
  set π := criticalOccurrenceProductQuotient p
  have hπ : Function.Surjective π :=
    productBinaryQuotient_surjective _ _ _ _ (criticalOccurrenceQuotient_surjective p)
  set F : Subgroup (∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) → Prop :=
    fun H ↦ ∀ x, H.map (Pi.evalMonoidHom (CriticalOccurrenceGroup p) x) = ⊤ with hF
  haveI : Fintype (CriticalModelSubgroups p) := Fintype.ofFinite _
  haveI : Fintype (Submodule (ZMod 2) (Fin p.rank → ZMod 2)) := Fintype.ofFinite _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 le_rfl (Nat.factorial_pos _))
  -- the order of every canonical lift is in range
  have hlift : ∀ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
      |g (2 ^ (p.kernelRank + Module.finrank (ZMod 2) U))| ≤ B := by
    intro U
    rw [← criticalCanonicalLift_card p U]
    refine hB _ Nat.card_pos ?_
    exact (Subgroup.card_le_card_group _).trans (criticalOccurrenceProduct_card_le p)
  -- split the model subgroups
  rw [finsum_eq_sum_of_fintype,
    ← Fintype.sum_subtype_add_sum_subtype (CriticalModelIsCanonical p)]
  -- the canonical part is a sum over the full subspaces
  have hcan : ∑ K : CriticalCanonicalModelSubgroups p, g (Nat.card K.1.1) =
      ∑ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // F (canonicalLift π U)},
        g (2 ^ (p.kernelRank + Module.finrank (ZMod 2) U.1)) := by
    rw [Fintype.sum_equiv (criticalCanonicalModelEquivOccurrences p)
      (fun K ↦ g (Nat.card K.1.1)) (fun H ↦ g (Nat.card H.1))
      (fun K ↦ by rw [← criticalModelSubgroupsEquivOccurrences_card p K.1]; rfl)]
    rw [← Fintype.sum_equiv (canonicalLiftFilterEquiv π hπ F)
      (fun U ↦ g (Nat.card (canonicalLift π U.1))) (fun H ↦ g (Nat.card H.1)) (fun _ ↦ rfl)]
    exact Fintype.sum_congr _ _ (fun U ↦ by rw [criticalCanonicalLift_card])
  -- all subspaces
  have hall : ∑ k ∈ Finset.range (p.rank + 1),
      (binaryGaussianCoefficient p.rank k : ℝ) * g (2 ^ (p.kernelRank + k)) =
      ∑ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // F (canonicalLift π U)},
        g (2 ^ (p.kernelRank + Module.finrank (ZMod 2) U.1)) +
      ∑ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ F (canonicalLift π U)},
        g (2 ^ (p.kernelRank + Module.finrank (ZMod 2) U.1)) := by
    rw [Fintype.sum_subtype_add_sum_subtype (fun U ↦ F (canonicalLift π U))
      (fun U ↦ g (2 ^ (p.kernelRank + Module.finrank (ZMod 2) U))),
      ← finsum_eq_sum_of_fintype,
      finsum_submodule_finrank p.rank (fun k ↦ g (2 ^ (p.kernelRank + k)))]
  -- the counts
  have hfull : Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // F (canonicalLift π U)} =
      Nat.card (CriticalCanonicalModelSubgroups p) :=
    (Nat.card_congr ((canonicalLiftFilterEquiv π hπ F).trans
      (criticalCanonicalModelEquivOccurrences p).symm))
  have hsplit : (Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) //
      ¬ F (canonicalLift π U)} : ℝ) =
      (binarySubspaceCount p.rank : ℝ) - Nat.card (CriticalCanonicalModelSubgroups p) := by
    have h := Nat.card_congr (Equiv.sumCompl (fun U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) ↦
      F (canonicalLift π U)))
    rw [Nat.card_sum] at h
    unfold binarySubspaceCount
    rw [← h, hfull]
    push_cast
    ring
  have hnon : |∑ K : CriticalNoncanonicalModelSubgroups p, g (Nat.card K.1.1)| ≤
      B * Nat.card (CriticalNoncanonicalModelSubgroups p) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ (fun K _ ↦ hB _ Nat.card_pos ?_)
    exact criticalModel_card_le p K.1.1
  have hbad : |∑ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ F (canonicalLift π U)},
      g (2 ^ (p.kernelRank + Module.finrank (ZMod 2) U.1))| ≤
      B * Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ F (canonicalLift π U)} := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun U _ ↦ hlift U.1)
  rw [hcan, hall, hsplit.symm.symm] at *
  rw [← hsplit] at *
  have hid : ∑ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // F (canonicalLift π U)},
        g (2 ^ (p.kernelRank + Module.finrank (ZMod 2) U.1)) +
      ∑ K : CriticalNoncanonicalModelSubgroups p, g (Nat.card K.1.1) -
      (∑ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // F (canonicalLift π U)},
        g (2 ^ (p.kernelRank + Module.finrank (ZMod 2) U.1)) +
      ∑ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ F (canonicalLift π U)},
        g (2 ^ (p.kernelRank + Module.finrank (ZMod 2) U.1))) =
      ∑ K : CriticalNoncanonicalModelSubgroups p, g (Nat.card K.1.1) -
      ∑ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ F (canonicalLift π U)},
        g (2 ^ (p.kernelRank + Module.finrank (ZMod 2) U.1)) := by ring
  rw [hid]
  refine (abs_sub _ _).trans ?_
  rw [mul_add]
  exact add_le_add hnon hbad

end SymmetricSubgroupAsymptotics

end
