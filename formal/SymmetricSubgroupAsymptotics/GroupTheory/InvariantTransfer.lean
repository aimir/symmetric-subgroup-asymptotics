module

public import SymmetricSubgroupAsymptotics.GroupTheory.OrderTransfer

@[expose] public section

/-!
# The mean of an isomorphism invariant of a random subgroup

Let `f` be a real function of groups that depends only on the isomorphism type
(`IsGroupInvariant`), with `|f| ≤ B` on the finite groups of order at most `(2R)!`. If T1 holds,
then the mean of `f(H)` over the subgroups `H` of `S_{2R}` is the model mean of `f` up to
`O(B 2^{-cR})` (`even_invariantMean_transfer_of_T1`). In the model, a profile `p` of rank `R` is
chosen with probability proportional to `w_p`, a subspace `U` of `F_2^R` uniformly, and `f` is
evaluated at the canonical model subgroup over `U` (`evenInvariantModelMean`).

The proof is that of `even_orderMean_transfer_of_T1`, with `f(H)` in place of `g(|H|)`. A
relabelling of the points is an isomorphism of subgroups, so `f` is constant on the fibres used
there (`assembledOrbitProfilesOn_fin_invariantSum`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators Classical
open Filter

namespace SymmetricSubgroupAsymptotics

/-- A real function of groups that depends only on the isomorphism type. -/
def IsGroupInvariant (f : ∀ (G : Type) [Group G], ℝ) : Prop :=
  ∀ (G H : Type) [Group G] [Group H], (G ≃* H) → f G = f H

theorem IsGroupInvariant.relabel {f : ∀ (G : Type) [Group G], ℝ} (hf : IsGroupInvariant f)
    {X Y : Type} (e : X ≃ Y) (K : Subgroup (Equiv.Perm X)) :
    f (relabelSubgroup e K) = f K :=
  (hf _ _ (e.permCongrHom.subgroupMap K)).symm

theorem OrbitProfileFamilyNatural.and_invariant {ι : Type} {Ω : ι → Type} {m : ι → ℕ}
    {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
    {P : Subgroup (Equiv.Perm (OrbitProfilePoints Ω m)) → Prop}
    (h : OrbitProfileFamilyNatural Ω m U P) {f : ∀ (G : Type) [Group G], ℝ}
    (hf : IsGroupInvariant f) (v : ℝ) :
    OrbitProfileFamilyNatural Ω m U (fun K ↦ P K ∧ f K = v) :=
  fun w hw K hK ↦ ⟨h w hw K hK.1, by rw [hf.relabel]; exact hK.2⟩

/-- The assembled subgroups with a given value of `f` are the assembled subgroups of the family
of model subgroups with that value. -/
def assembledInvariantFiberEquiv {τ ι X : Type} {Ω : ι → Type} (m : τ → ι → ℕ)
    (P : ∀ t, Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) → Prop)
    {f : ∀ (G : Type) [Group G], ℝ} (hf : IsGroupInvariant f) (v : ℝ) :
    {H : AssembledOrbitProfilesOn m P X // f H.1 = v} ≃
      AssembledOrbitProfilesOn m (fun t K ↦ P t K ∧ f K = v) X where
  toFun H := ⟨H.1.1, by
    obtain ⟨t, e, K, hK, hKH⟩ := H.1.2
    exact ⟨t, e, K, ⟨hK, by rw [← hf.relabel e K, hKH]; exact H.2⟩, hKH⟩⟩
  invFun H := ⟨⟨H.1, by
    obtain ⟨t, e, K, hK, hKH⟩ := H.2
    exact ⟨t, e, K, hK.1, hKH⟩⟩, by
    obtain ⟨t, e, K, hK, hKH⟩ := H.2
    change f H.1 = v
    rw [← hKH, hf.relabel]
    exact hK.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A finite sum, grouped by the values of the summand. -/
theorem finsum_eq_sum_value {α : Type*} [Finite α] (φ : α → ℝ) (S : Finset ℝ)
    (hS : ∀ x, φ x ∈ S) :
    ∑ᶠ x, φ x = ∑ v ∈ S, v * Nat.card {x // φ x = v} := by
  haveI : Fintype α := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := φ) (fun x _ ↦ hS x)]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_congr rfl (fun x hx ↦ (Finset.mem_filter.mp hx).2), Finset.sum_const,
    nsmul_eq_mul, mul_comm]
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

/-- The sum of an isomorphism invariant over an assembled family of subgroups of `S_n`. -/
theorem assembledOrbitProfilesOn_fin_invariantSum {τ ι : Type} [Fintype τ] [Fintype ι]
    {Ω : ι → Type} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    {m : τ → ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}
    {P : ∀ t, Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) → Prop}
    (n : ℕ) (hn : ∀ t, ∑ i, m t i * Fintype.card (Ω i) = n)
    (hm : Function.Injective m)
    (hfull : ∀ t K, P t K → OrbitProfileFull U 1 K)
    (hnatural : ∀ t, OrbitProfileFamilyNatural Ω (m t) U (P t))
    (htrans : ∀ i (x y : Ω i), ∃ u : U i, (u : Equiv.Perm (Ω i)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U) {f : ∀ (G : Type) [Group G], ℝ}
    (hf : IsGroupInvariant f) :
    ∑ᶠ H : AssembledOrbitProfilesOn m P (Fin n), f H.1 =
      ∑ t, (n.factorial : ℝ) * (∑ᶠ K : {K // P t K}, f K.1) /
        (∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m t i *
          (m t i).factorial) := by
  obtain ⟨S, hS1, hS2⟩ : ∃ S : Finset ℝ, (∀ H : Subgroup (Equiv.Perm (Fin n)), f H ∈ S) ∧
      ∀ t (K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t)))), f K ∈ S := by
    have h1 : (Set.range (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ f H)).Finite :=
      Set.finite_range _
    have h2 : (⋃ t, Set.range (fun K : Subgroup (Equiv.Perm (OrbitProfilePoints Ω (m t))) ↦
        f K)).Finite := Set.finite_iUnion (fun t ↦ Set.finite_range _)
    refine ⟨(h1.union h2).toFinset, fun H ↦ ?_, fun t K ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact Or.inl ⟨H, rfl⟩
    · rw [Set.Finite.mem_toFinset]
      exact Or.inr (Set.mem_iUnion.mpr ⟨t, K, rfl⟩)
  set D : τ → ℝ := fun t ↦
    ∏ i, (Nat.card (Subgroup.normalizer (U i : Set (Equiv.Perm (Ω i)))) : ℝ) ^ m t i *
      (m t i).factorial with hD
  have hfib : ∀ v, (Nat.card {H : AssembledOrbitProfilesOn m P (Fin n) // f H.1 = v} : ℝ) =
      ∑ t, (n.factorial : ℝ) * Nat.card {K // P t K ∧ f K = v} / D t := by
    intro v
    rw [Nat.card_congr (assembledInvariantFiberEquiv m P hf v)]
    have h := assembledOrbitProfilesOn_fin_card_rat (P := fun t K ↦ P t K ∧ f K = v)
      n hn hm (fun t K hK ↦ hfull t K hK.1) (fun t ↦ (hnatural t).and_invariant hf v) htrans
      hsep
    have h' := congrArg (fun x : ℚ ↦ (x : ℝ)) h
    push_cast at h'
    rw [h']
  have hmod : ∀ t, ∑ᶠ K : {K // P t K}, f K.1 =
      ∑ v ∈ S, v * Nat.card {K // P t K ∧ f K = v} := by
    intro t
    rw [finsum_eq_sum_value (fun K : {K // P t K} ↦ f K.1) S (fun K ↦ hS2 t K.1)]
    apply Finset.sum_congr rfl
    intro v _
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (P t) (fun K ↦ f K = v))]
  rw [finsum_eq_sum_value (fun H : AssembledOrbitProfilesOn m P (Fin n) ↦ f H.1) S
    (fun H ↦ hS1 H.1)]
  simp_rw [hfib, hmod]
  change ∑ v ∈ S, v * ∑ t, (n.factorial : ℝ) * Nat.card {K // P t K ∧ f K = v} / D t =
    ∑ t, (n.factorial : ℝ) * (∑ v ∈ S, v * Nat.card {K // P t K ∧ f K = v}) / D t
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The sum of an isomorphism invariant over the critical subgroups of `S_{2R}`. -/
theorem evenCritical_invariantSum (R : ℕ) {f : ∀ (G : Type) [Group G], ℝ}
    (hf : IsGroupInvariant f) :
    ∑ᶠ H : EvenCriticalSubgroups R, f H.1 =
      ((2 * R).factorial : ℝ) * ∑ p : criticalProfiles R, (p.1.weight : ℝ) *
        ∑ᶠ K : CriticalModelSubgroups p.1, f K.1 := by
  have hn (p : criticalProfiles R) :
      ∑ i, p.1.multiplicity i * Fintype.card (criticalActionPoints i) = 2 * R := by
    rw [p.1.physical_degree, (mem_criticalProfiles R p.1).mp p.2]
  have hm : Function.Injective (fun p : criticalProfiles R ↦ p.1.multiplicity) := by
    intro p q h
    exact Subtype.ext (CriticalProfile.multiplicity_injective h)
  rw [assembledOrbitProfilesOn_fin_invariantSum
    (m := fun p : criticalProfiles R ↦ p.1.multiplicity)
    (P := fun p ↦ OrbitProfileFull (m := p.1.multiplicity) criticalActionSubgroup 1)
    (2 * R) hn hm (fun _ _ h ↦ h)
    (fun p ↦ orbitProfileFull_family_natural p.1.multiplicity criticalActionSubgroup)
    criticalAction_transitive criticalAction_types_separated hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hw : (∏ i, (Nat.card (Subgroup.normalizer (criticalActionSubgroup i :
      Set (Equiv.Perm (criticalActionPoints i)))) : ℝ) ^ p.1.multiplicity i *
        (p.1.multiplicity i).factorial)⁻¹ = (p.1.weight : ℝ) := by
    have h := congrArg (fun x : ℚ ↦ (x : ℝ)) p.1.original_normalizer_weight
    push_cast at h
    exact h
  rw [div_eq_mul_inv, hw]
  ring

/-! ### The model sums of one profile and of all profiles of a rank -/

/-- Transport to the product of the orbit actions is an isomorphism of model subgroups. -/
theorem criticalModelSubgroupsEquivOccurrences_invariant (p : CriticalProfile)
    {f : ∀ (G : Type) [Group G], ℝ} (hf : IsGroupInvariant f) (K : CriticalModelSubgroups p) :
    f (criticalModelSubgroupsEquivOccurrences p K).1 = f K.1 := by
  have hK := orbitProfileFull_le_product_range K.2
  have hinj := orbitProfileProductAction_injective p.multiplicity criticalActionSubgroup
  change f ((K.1.comap (orbitProfileProductAction p.multiplicity criticalActionSubgroup)).map
    (criticalProfileOccurrenceEquiv p).toMonoidHom) = _
  calc f ((K.1.comap (orbitProfileProductAction p.multiplicity criticalActionSubgroup)).map
        (criticalProfileOccurrenceEquiv p).toMonoidHom)
      = f (K.1.comap (orbitProfileProductAction p.multiplicity criticalActionSubgroup)) :=
        (hf _ _ ((criticalProfileOccurrenceEquiv p).subgroupMap _)).symm
    _ = f ((K.1.comap (orbitProfileProductAction p.multiplicity criticalActionSubgroup)).map
          (orbitProfileProductAction p.multiplicity criticalActionSubgroup)) :=
        hf _ _ (Subgroup.equivMapOfInjective _ _ hinj)
    _ = f K.1 := by rw [Subgroup.map_comap_eq_self hK]

theorem isGroupInvariant_bound_nonneg {f : ∀ (G : Type) [Group G], ℝ} {B : ℝ} {k : ℕ}
    (hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ k.factorial → |f G| ≤ B) :
    0 ≤ B :=
  (abs_nonneg _).trans (hB Unit (by rw [Nat.card_unique]; exact Nat.factorial_pos _))

/-- The sum of an isomorphism invariant over the model subgroups of a profile is its sum over the
canonical model subgroups of all subspaces, up to the noncanonical model subgroups and the
subspaces whose canonical model subgroup is not full. -/
theorem criticalModel_invariantSum_error (p : CriticalProfile)
    {f : ∀ (G : Type) [Group G], ℝ} (hf : IsGroupInvariant f) (B : ℝ)
    (hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * p.rank).factorial → |f G| ≤ B) :
    |(∑ᶠ K : CriticalModelSubgroups p, f K.1) -
        ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
          f (canonicalLift (criticalOccurrenceProductQuotient p) U)| ≤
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
  have hlift : ∀ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2), |f (canonicalLift π U)| ≤ B :=
    fun U ↦ hB _ ((Subgroup.card_le_card_group _).trans (criticalOccurrenceProduct_card_le p))
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_subtype_add_sum_subtype (CriticalModelIsCanonical p),
    ← Fintype.sum_subtype_add_sum_subtype (fun U ↦ F (canonicalLift π U))]
  have hcan : ∑ K : CriticalCanonicalModelSubgroups p, f K.1.1 =
      ∑ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // F (canonicalLift π U)},
        f (canonicalLift π U.1) := by
    rw [Fintype.sum_equiv (criticalCanonicalModelEquivOccurrences p)
      (fun K ↦ f K.1.1) (fun H ↦ f H.1)
      (fun K ↦ by rw [← criticalModelSubgroupsEquivOccurrences_invariant p hf K.1]; rfl)]
    exact (Fintype.sum_equiv (canonicalLiftFilterEquiv π hπ F)
      (fun U ↦ f (canonicalLift π U.1)) (fun H ↦ f H.1) (fun _ ↦ rfl)).symm
  have hfull : Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // F (canonicalLift π U)} =
      Nat.card (CriticalCanonicalModelSubgroups p) :=
    Nat.card_congr ((canonicalLiftFilterEquiv π hπ F).trans
      (criticalCanonicalModelEquivOccurrences p).symm)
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
  have hnon : |∑ K : CriticalNoncanonicalModelSubgroups p, f K.1.1| ≤
      B * Nat.card (CriticalNoncanonicalModelSubgroups p) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun K _ ↦ hB _ (criticalModel_card_le p K.1.1))
  have hbad : |∑ U : {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ F (canonicalLift π U)},
      f (canonicalLift π U.1)| ≤
      B * Nat.card {U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) // ¬ F (canonicalLift π U)} := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun U _ ↦ hlift U.1)
  rw [hcan, ← hsplit, add_sub_add_left_eq_sub]
  refine (abs_sub _ _).trans ?_
  rw [mul_add]
  exact add_le_add hnon hbad

/-- The model sums of one profile, with the relative errors of the canonical and noncanonical
model subgroups. -/
theorem criticalModel_invariantSum_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ p : CriticalProfile, N ≤ p.rank →
      ∀ {f : ∀ (G : Type) [Group G], ℝ}, IsGroupInvariant f → ∀ B : ℝ,
      (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * p.rank).factorial → |f G| ≤ B) →
      |(∑ᶠ K : CriticalModelSubgroups p, f K.1) -
          ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
            f (canonicalLift (criticalOccurrenceProductQuotient p) U)| ≤
        B * binarySubspaceCount p.rank * C *
          ((p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) +
            (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
  obtain ⟨C, hC, N, -, hcan⟩ := criticalCanonicalModelSubgroups_relative_error
  set E : ℝ := exceptionalGaussianConstant / eulerProduct with hE
  have hE0 : 0 < E := div_pos exceptionalGaussianConstant_pos euler_positive
  refine ⟨C + E, by positivity, N, fun p hp f hf B hB ↦ ?_⟩
  have hB0 : 0 ≤ B := isGroupInvariant_bound_nonneg hB
  have h := criticalModel_invariantSum_error p hf B hB
  have hG : (0 : ℝ) < binarySubspaceCount p.rank := by
    exact_mod_cast binarySubspaceCount_pos p.rank
  have hGs : (binaryGaussianSum p.rank : ℝ) = binarySubspaceCount p.rank := by
    exact_mod_cast (binarySubspaceCount_eq_gaussianSum p.rank).symm
  have hnc := criticalNoncanonicalModelSubgroups_card_le p
  rw [hGs] at hnc
  have hc := hcan p hp
  have hdef : (binarySubspaceCount p.rank : ℝ) - Nat.card (CriticalCanonicalModelSubgroups p) ≤
      C * p.rank * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) * binarySubspaceCount p.rank := by
    have h1 := (abs_le.mp hc).1
    have h2 : (Nat.card (CriticalCanonicalModelSubgroups p) : ℝ) / binarySubspaceCount p.rank *
        binarySubspaceCount p.rank = Nat.card (CriticalCanonicalModelSubgroups p) := by
      field_simp
    nlinarith
  have hx : 0 ≤ (p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) := by positivity
  have hy : 0 ≤ (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) := by positivity
  refine h.trans ?_
  have hsum : (Nat.card (CriticalNoncanonicalModelSubgroups p) : ℝ) +
      ((binarySubspaceCount p.rank : ℝ) - Nat.card (CriticalCanonicalModelSubgroups p)) ≤
      binarySubspaceCount p.rank * (C + E) *
        ((p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) +
          (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8))) := by
    nlinarith [mul_nonneg hG.le (mul_nonneg hE0.le hx), mul_nonneg hG.le (mul_nonneg hC.le hy)]
  calc _ ≤ B * (binarySubspaceCount p.rank * (C + E) *
        ((p.rank : ℝ) * (2 : ℝ) ^ (-(p.rank : ℝ) / 2) +
          (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)))) :=
        mul_le_mul_of_nonneg_left hsum hB0
    _ = _ := by ring

/-- The model sums of all profiles of rank `R`. -/
theorem criticalProfiles_invariantSum_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∀ {f : ∀ (G : Type) [Group G], ℝ}, IsGroupInvariant f → ∀ B : ℝ,
      (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) →
      |∑ p ∈ criticalProfiles R, (p.weight : ℝ) * (∑ᶠ K : CriticalModelSubgroups p, f K.1) -
          ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
            ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
              f (canonicalLift (criticalOccurrenceProductQuotient p) U)| ≤
        B * binarySubspaceCount R * C *
          ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) * criticalCoefficient R +
            perturbedProfileCoefficient R) := by
  obtain ⟨C, hC, N, h⟩ := criticalModel_invariantSum_bound
  refine ⟨C, hC, N, fun R hR f hf B hB ↦ ?_⟩
  have hB0 : 0 ≤ B := isGroupInvariant_bound_nonneg hB
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ p ∈ criticalProfiles R, |(p.weight : ℝ) *
        (∑ᶠ K : CriticalModelSubgroups p, f K.1) -
          (p.weight : ℝ) * ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
            f (canonicalLift (criticalOccurrenceProductQuotient p) U)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ criticalProfiles R, (p.weight : ℝ) * (B * binarySubspaceCount R * C *
          ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) +
            (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)))) := by
        apply Finset.sum_le_sum
        intro p hp
        have hr : p.rank = R := (mem_criticalProfiles R p).mp hp
        have hw := profileWeight_nonneg_real p
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
        apply mul_le_mul_of_nonneg_left _ hw
        have hp' := h p (by rw [hr]; exact hR) hf B (by rw [hr]; exact hB)
        refine hp'.trans (le_of_eq ?_)
        rw [hr]
    _ = _ := by
        unfold perturbedProfileCoefficient
        rw [← profileWeight_sum_real, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring

/-! ### The transfer -/

/-- The model mean of `f` at degree `2R`: the mean of `f` of the canonical model subgroup over
`U`, with the profile `p` of rank `R` chosen with probability proportional to `w_p` and the
subspace `U` of `F_2^R` uniformly. -/
def evenInvariantModelMean (R : ℕ) (f : ∀ (G : Type) [Group G], ℝ) : ℝ :=
  (∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
      ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
        f (canonicalLift (criticalOccurrenceProductQuotient p) U)) /
    ((criticalCoefficient R : ℝ) * binarySubspaceCount R)

theorem evenInvariantModelMean_abs_le (R : ℕ) (f : ∀ (G : Type) [Group G], ℝ) (B : ℝ)
    (hB : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) :
    |evenInvariantModelMean R f| ≤ B := by
  unfold evenInvariantModelMean
  have hc : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  rw [abs_div, abs_of_pos (mul_pos hc hG), div_le_iff₀ (mul_pos hc hG)]
  calc _ ≤ ∑ p ∈ criticalProfiles R, |(p.weight : ℝ) *
        ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
          f (canonicalLift (criticalOccurrenceProductQuotient p) U)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ criticalProfiles R, (p.weight : ℝ) * (B * binarySubspaceCount R) := by
        apply Finset.sum_le_sum
        intro p hp
        have hr : p.rank = R := (mem_criticalProfiles R p).mp hp
        have hw := profileWeight_nonneg_real p
        rw [abs_mul, abs_of_nonneg hw]
        apply mul_le_mul_of_nonneg_left _ hw
        have h := finsum_abs_le_card
          (fun U : Submodule (ZMod 2) (Fin p.rank → ZMod 2) ↦
            f (canonicalLift (criticalOccurrenceProductQuotient p) U)) B
          (fun U ↦ hB _ ((Subgroup.card_le_card_group _).trans
            (by rw [← hr]; exact criticalOccurrenceProduct_card_le p)))
        have hcard : (Nat.card (Submodule (ZMod 2) (Fin p.rank → ZMod 2)) : ℝ) =
            binarySubspaceCount R := by
          rw [← hr]
          rfl
        rw [hcard] at h
        exact h
    _ = B * (criticalCoefficient R * binarySubspaceCount R) := by
        rw [← Finset.sum_mul, profileWeight_sum_real]
        ring

/-- If T1 holds, the mean of `f(H)` over the subgroups `H` of `S_{2R}` is the model mean up to
`O(B 2^{-cR})`, for every isomorphism invariant `f` with `|f| ≤ B` on the finite groups of order
at most `(2R)!`. -/
theorem even_invariantMean_transfer_of_T1 (hT1 : T1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      ∀ {f : ∀ (G : Type) [Group G], ℝ}, IsGroupInvariant f → ∀ B : ℝ,
      (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ (2 * R).factorial → |f G| ≤ B) →
      |(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), f H) / subgroupCount (2 * R) -
          evenInvariantModelMean R f| ≤ K * B * (2 : ℝ) ^ (-c * R) := by
  obtain ⟨c1, K1, hc1, hK1, N1, hnon⟩ := noncriticalSubgroupCount_le_of_T1 hT1
  obtain ⟨cT, KT, hcT, hKT, NT, -, hT⟩ := hT1
  obtain ⟨C, hC, NS, hsector⟩ := criticalProfiles_invariantSum_bound
  obtain ⟨NP, hNP, hpert⟩ := perturbedProfileCoefficient_ratio_exponential
  obtain ⟨NL, hNL⟩ := eventually_atTop.mp
    (eventually_rank_mul_exponential_le (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨Nh, hNh⟩ := eventually_small (K := KT) (by positivity : 0 < 2 * cT)
  set c : ℝ := min (min (2 * c1) (2 * cT)) (1 / 32) with hcdef
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hc1' : c ≤ 2 * c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hcT' : c ≤ 2 * cT := (min_le_left _ _).trans (min_le_right _ _)
  have hc32 : c ≤ 1 / 32 := min_le_right _ _
  refine ⟨c, K1 + 2 * C * (1 + 256 * Real.pi) + 2 * KT, hc0, by positivity,
    max (max NT N1) (max (max NS NP) (max NL Nh)), fun R hR f hf B hB ↦ ?_⟩
  have hRT : NT ≤ 2 * R := by omega
  have hR1 : N1 ≤ 2 * R := by omega
  have hRS : NS ≤ R := by omega
  have hRP : NP ≤ R := by omega
  have hRL : NL ≤ R := by omega
  have hRh : Nh ≤ R := by omega
  have hB0 : 0 ≤ B := isGroupInvariant_bound_nonneg hB
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hcast : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
  set s : ℝ := (subgroupCount (2 * R) : ℝ) with hs
  set L : ℝ := exactBenchmark (2 * R) with hLdef
  set μ := evenInvariantModelMean R f with hμ
  have hs0 : 0 < s :=
    Nat.cast_pos.mpr (show 0 < subgroupCount (2 * R) from Nat.card_pos)
  have hcR : (0 : ℝ) < criticalCoefficient R := by exact_mod_cast criticalCoefficient_pos R
  have hG : (0 : ℝ) < binarySubspaceCount R := by exact_mod_cast binarySubspaceCount_pos R
  have hfac : (0 : ℝ) < (2 * R).factorial := by exact_mod_cast Nat.factorial_pos _
  have hL : L = ((2 * R).factorial : ℝ) * binarySubspaceCount R * criticalCoefficient R :=
    exactBenchmark_two_mul R
  have hL0 : 0 < L := by rw [hL]; positivity
  have hsplit := finsum_subgroup_split (evenCriticalEquiv R) (fun H ↦ H.1) (fun _ ↦ rfl)
    (fun H ↦ f H)
  have hcrit := evenCritical_invariantSum R hf
  have hS := hsector R hRS hf B hB
  have hnc : |∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R))) //
      ¬ IsCriticalSubgroup (2 * R) H}, f H.1| ≤ B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R)) * s) := by
    refine (finsum_abs_le_card _ B (fun H ↦ hB _ ?_)).trans ?_
    · calc Nat.card H.1 ≤ Nat.card (Equiv.Perm (Fin (2 * R))) := Subgroup.card_le_card_group _
        _ = _ := by rw [Nat.card_perm, Nat.card_fin]
    · have := hnon (2 * R) hR1
      rw [hcast] at this
      exact mul_le_mul_of_nonneg_left this hB0
  have hmain : L * μ = ((2 * R).factorial : ℝ) * ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
      ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
        f (canonicalLift (criticalOccurrenceProductQuotient p) U) := by
    rw [hμ, evenInvariantModelMean, hL]
    field_simp
  have hcritsum : ∑ᶠ H : EvenCriticalSubgroups R, f H.1 =
      ((2 * R).factorial : ℝ) * ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
        ∑ᶠ K : CriticalModelSubgroups p, f K.1 := by
    rw [hcrit, Finset.sum_coe_sort (criticalProfiles R)
      (fun p ↦ (p.weight : ℝ) * ∑ᶠ K : CriticalModelSubgroups p, f K.1)]
  have hrank := hNL R hRL
  have hpertR := hpert R hRP
  have hrank' : (R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) ≤ (2 : ℝ) ^ (-(1 / 4) * (R : ℝ)) := by
    convert hrank using 2 <;> ring
  have hpert' : perturbedProfileCoefficient R / criticalCoefficient R ≤
      256 * Real.pi * (2 : ℝ) ^ (-(1 / 32) * (R : ℝ)) := by
    convert hpertR using 2; ring
  set e₂ : ℝ := C * ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) +
    perturbedProfileCoefficient R / criticalCoefficient R) with he₂
  have he₂0 : 0 ≤ e₂ := by
    have := perturbedProfileCoefficient_nonneg R
    positivity
  have hA : |(∑ᶠ H : Subgroup (Equiv.Perm (Fin (2 * R))), f H) - L * μ| ≤
      B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R))) * s + B * e₂ * L := by
    rw [hsplit, hcritsum, hmain]
    have hid : ((2 * R).factorial : ℝ) * ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
          ∑ᶠ K : CriticalModelSubgroups p, f K.1 +
        ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R))) // ¬ IsCriticalSubgroup (2 * R) H},
          f H.1 -
        ((2 * R).factorial : ℝ) * ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
          ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
            f (canonicalLift (criticalOccurrenceProductQuotient p) U) =
        ((2 * R).factorial : ℝ) * (∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
          ∑ᶠ K : CriticalModelSubgroups p, f K.1 -
          ∑ p ∈ criticalProfiles R, (p.weight : ℝ) *
          ∑ᶠ U : Submodule (ZMod 2) (Fin p.rank → ZMod 2),
            f (canonicalLift (criticalOccurrenceProductQuotient p) U)) +
        ∑ᶠ H : {H : Subgroup (Equiv.Perm (Fin (2 * R))) // ¬ IsCriticalSubgroup (2 * R) H},
          f H.1 := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hfac]
    have h1 : ((2 * R).factorial : ℝ) * (B * binarySubspaceCount R * C *
        ((R : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / 2) * criticalCoefficient R +
          perturbedProfileCoefficient R)) = B * e₂ * L := by
      rw [he₂, hL]
      field_simp
    have h2 := mul_le_mul_of_nonneg_left hS hfac.le
    rw [h1] at h2
    linarith
  have hTR := hT (2 * R) hRT
  rw [← hs, ← hLdef] at hTR
  have hsmall : KT * (2 : ℝ) ^ (-(2 * cT) * R) ≤ 1 / 2 := hNh R hRh
  have hTR' : |s / L - 1| ≤ KT * (2 : ℝ) ^ (-(2 * cT) * R) := by
    refine hTR.trans (le_of_eq ?_)
    rw [hcast]
    ring_nf
  have hμB : |μ| ≤ B := evenInvariantModelMean_abs_le R f B hB
  have hmainineq := transfer_algebra hs0 hL0 hB0 he₂0 hsmall hμB hA hTR'
  refine hmainineq.trans ?_
  have hx1 : (2 : ℝ) ^ (-c1 * (2 * R)) ≤ (2 : ℝ) ^ (-c * R) := by
    rw [show -c1 * (2 * (R : ℝ)) = -(2 * c1) * R by ring]
    exact two_rpow_mono hR0 hc1'
  have hx2 : (2 : ℝ) ^ (-(2 * cT) * R) ≤ (2 : ℝ) ^ (-c * R) := two_rpow_mono hR0 hcT'
  have hx3 : (2 : ℝ) ^ (-(1 / 32) * (R : ℝ)) ≤ (2 : ℝ) ^ (-c * R) := two_rpow_mono hR0 hc32
  have hx4 : (2 : ℝ) ^ (-(1 / 4) * (R : ℝ)) ≤ (2 : ℝ) ^ (-c * R) :=
    two_rpow_mono hR0 (hc32.trans (by norm_num))
  have he2b : e₂ ≤ C * (1 + 256 * Real.pi) * (2 : ℝ) ^ (-c * R) := by
    rw [he₂]
    have := add_le_add (hrank'.trans hx4) (hpert'.trans (mul_le_mul_of_nonneg_left hx3
      (by positivity)))
    nlinarith
  have hpos : 0 ≤ (2 : ℝ) ^ (-c * R) := by positivity
  calc B * (K1 * (2 : ℝ) ^ (-c1 * (2 * R)) + 2 * e₂ + 2 * (KT * (2 : ℝ) ^ (-(2 * cT) * R)))
      ≤ B * (K1 * (2 : ℝ) ^ (-c * R) + 2 * (C * (1 + 256 * Real.pi) * (2 : ℝ) ^ (-c * R)) +
          2 * (KT * (2 : ℝ) ^ (-c * R))) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        have := mul_le_mul_of_nonneg_left hx1 hK1.le
        have := mul_le_mul_of_nonneg_left hx2 hKT.le
        linarith
    _ = _ := by ring

end SymmetricSubgroupAsymptotics
