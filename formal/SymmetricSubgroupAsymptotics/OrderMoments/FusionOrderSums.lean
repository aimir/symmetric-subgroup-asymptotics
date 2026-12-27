module

public import SymmetricSubgroupAsymptotics.Capacity.FusionFiniteMenu
public import SymmetricSubgroupAsymptotics.OrderMoments.OrderMomentAssembly

@[expose] public section

/-!
# The fusion bounds weighted by order

The weighted forms of the original-weight fusion bounds (`fusionOrbitFamily_card_le`,
`fusionPhysical_original_weight`, and `fusionPhysical_finite_menu_degree`). A subgroup `H` of
`U × S_b` with complement image `J` has `|H| ≤ |U| |J|` (`card_le_card_mul_card_map_snd`).
So the weighted family is bounded by the same sum over complements `J`, with each term
weighted by `|U|^s |J|^s`. In the finite menu the cold part counts the complements with weight
`|J|^s`, which is the order moment of `S_b`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
attribute [local instance] Fintype.ofFinite

namespace SymmetricSubgroupAsymptotics.OrderMoments

/-! ### Orders in a product -/

/-- A subgroup of `A × G` has order at most `|A|` times the order of its image in `G`. -/
theorem card_le_card_mul_card_map_snd {A G : Type*} [Group A] [Group G] [Finite A]
    [Finite G] (H : Subgroup (A × G)) :
    Nat.card H ≤ Nat.card A * Nat.card (H.map (MonoidHom.snd A G)) := by
  let f : H →* G := (MonoidHom.snd A G).comp H.subtype
  have hrange : f.range = H.map (MonoidHom.snd A G) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hker : Nat.card f.ker ≤ Nat.card A := by
    apply Nat.card_le_card_of_injective (fun x : f.ker => (x.1.1 : A × G).1)
    intro x y hxy
    have hx : (x.1.1 : A × G).2 = 1 := x.2
    have hy : (y.1.1 : A × G).2 = 1 := y.2
    exact Subtype.ext (Subtype.ext (Prod.ext hxy (hx.trans hy.symm)))
  have hcard : Nat.card H = Nat.card f.ker * Nat.card f.range := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm]
  rw [hcard, ← hrange]
  exact Nat.mul_le_mul_right _ hker

/-! ### Pointing -/

section Pointing

variable {X : Type*}

/-- The weighted form of `fusionLabelledFamily_mul_le`, for a relabelling-invariant weight. -/
theorem fusionLabelledFamily_weightedSum_mul_le [Finite X]
    (S : Subgroup (Equiv.Perm X)) (P : Subgroup (Equiv.Perm X) → Prop)
    (hP : FusionLabelNatural S P) (φ : Subgroup (Equiv.Perm X) → ℝ) (hφ0 : ∀ K, 0 ≤ φ K)
    (hφ : ∀ (σ : Equiv.Perm X) K, φ (relabelSubgroup σ K) = φ K) :
    (∑ᶠ H : FusionLabelledFamily P, φ H.1) * Nat.card S ≤
      Nat.card (Equiv.Perm X) * ∑ᶠ K : {K // P K}, φ K.1 := by
  let f : Equiv.Perm X × {K // P K} → FusionLabelledFamily P :=
    fun p => ⟨relabelSubgroup p.1 p.2.1, ⟨p, rfl⟩⟩
  have hlow (H : FusionLabelledFamily P) : Nat.card S ≤ Nat.card {p // f p = H} := by
    obtain ⟨p, hp⟩ := H.2
    let inject : S → {q // f q = H} := fun s =>
      ⟨(p.1 * (s : Equiv.Perm X),
        ⟨relabelSubgroup (s : Equiv.Perm X)⁻¹ p.2.1,
          hP _ (S.inv_mem s.2) _ p.2.2⟩), by
        apply Subtype.ext
        change relabelSubgroup (p.1 * (s : Equiv.Perm X))
          (relabelSubgroup (s : Equiv.Perm X)⁻¹ p.2.1) = H.1
        rw [relabelSubgroup_mul]
        simpa using hp⟩
    apply Nat.card_le_card_of_injective inject
    intro s t he
    apply Subtype.ext
    have hh := congrArg (fun q : {q // f q = H} => q.1.1) he
    exact mul_left_cancel hh
  have hfib : ∑ p : Equiv.Perm X × {K // P K}, φ (f p).1 =
      ∑ H : FusionLabelledFamily P, (Nat.card {p // f p = H} : ℝ) * φ H.1 := by
    rw [← Finset.sum_fiberwise Finset.univ f (fun p => φ (f p).1)]
    apply Finset.sum_congr rfl
    intro H _
    rw [Finset.sum_congr rfl (g := fun _ => φ H.1) (fun p hp => by
      rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hprod : ∑ p : Equiv.Perm X × {K // P K}, φ (f p).1 =
      Nat.card (Equiv.Perm X) * ∑ K : {K // P K}, φ K.1 := by
    rw [Fintype.sum_prod_type]
    simp only [f, hφ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul, ← hprod, hfib]
  apply Finset.sum_le_sum
  intro H _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlow H) (hφ0 H.1)

/-- The weighted form of `fusion_original_pointing_bound`. -/
theorem fusion_original_pointing_weightedSum {Ω Z : Type*} [Fintype Ω] [Fintype Z]
    (U : Subgroup (Equiv.Perm Ω))
    (P : Subgroup (Equiv.Perm (Ω ⊕ Z)) → Prop)
    (hP : FusionLabelNatural (fusionPointingSymmetries U) P)
    (φ : Subgroup (Equiv.Perm (Ω ⊕ Z)) → ℝ) (hφ0 : ∀ K, 0 ≤ φ K)
    (hφ : ∀ (σ : Equiv.Perm (Ω ⊕ Z)) K, φ (relabelSubgroup σ K) = φ K) :
    ∑ᶠ H : FusionLabelledFamily P, φ H.1 ≤
      ((Fintype.card Ω + Fintype.card Z).factorial : ℝ) /
        ((Fintype.card Z).factorial *
          (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm Ω))) : ℝ)) *
            ∑ᶠ K : {K // P K}, φ K.1 := by
  have h := fusionLabelledFamily_weightedSum_mul_le (fusionPointingSymmetries U) P hP φ hφ0 hφ
  rw [fusionPointingSymmetries_card] at h
  have hn : Nat.card (Equiv.Perm (Ω ⊕ Z)) =
      (Fintype.card Ω + Fintype.card Z).factorial := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [hn] at h
  have hd : (0 : ℝ) < (Fintype.card Z).factorial *
      (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm Ω))) : ℝ) := by
    exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.card_pos)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).mpr
  push_cast at h
  convert h using 1
  ring

end Pointing

/-! ### The orbit family -/

section Orbit

variable {Ω Z : Type*} (U : Subgroup (Equiv.Perm Ω))

theorem card_relabelSubgroup' {X Y : Type*} (e : X ≃ Y) (K : Subgroup (Equiv.Perm X)) :
    Nat.card (relabelSubgroup e K) = Nat.card K :=
  (Nat.card_congr (e.permCongrHom.subgroupMap K).toEquiv).symm

/-- The weighted form of `fusionOrbitFamily_card_le`. -/
theorem fusionOrbitFamily_orderSum_le [Fintype Ω] [Fintype Z]
    (P : Subgroup (U × Equiv.Perm Z) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ) :
    ∑ᶠ K : FusionOrbitFamily U P, (Nat.card K.1 : ℝ) ^ s ≤
      ((Fintype.card Ω + Fintype.card Z).factorial : ℝ) /
        ((Fintype.card Z).factorial *
          (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm Ω))) : ℝ)) *
            ∑ᶠ H : {H // P H}, (Nat.card H.1 : ℝ) ^ s := by
  have h := fusion_original_pointing_weightedSum U (· ∈ FusionOrbitModel U P)
    (fusionOrbitModel_natural U P hP) (fun K => (Nat.card K : ℝ) ^ s) (fun _ => by positivity)
    (fun σ K => by rw [card_relabelSubgroup'])
  have hmodel : ∑ᶠ K : {K // K ∈ FusionOrbitModel U P}, (Nat.card K.1 : ℝ) ^ s =
      ∑ᶠ H : {H // P H}, (Nat.card H.1 : ℝ) ^ s := by
    let e : {H // P H} ≃ {K // K ∈ FusionOrbitModel U P} :=
      Equiv.ofInjective (fun H : {H // P H} => H.1.map (fusionOrbitAction U))
        (fun H K hHK => Subtype.ext (Subgroup.map_injective
          (fusionOrbitAction_injective (Z := Z) U) hHK))
    rw [← finsum_comp_equiv e (f := fun K : {K // K ∈ FusionOrbitModel U P} =>
      (Nat.card K.1 : ℝ) ^ s)]
    apply finsum_congr
    intro H
    change (Nat.card (H.1.map (fusionOrbitAction U)) : ℝ) ^ s = _
    rw [Subgroup.card_map_of_injective (fusionOrbitAction_injective U)]
  rw [hmodel] at h
  exact h

/-- The accepted full subgroups weighted by order: each Goursat datum `(N, J, β)` gives a
subgroup of order at most `|U| |J|`. -/
theorem fusionAccepted_orderSum_le [Finite Ω] [Finite Z]
    (P : Subgroup (U × Equiv.Perm Z) → Prop) (s : ℕ) :
    ∑ᶠ H : {H // FusionAcceptedOrbitPredicate U P H}, (Nat.card H.1 : ℝ) ^ s ≤
      (Nat.card U : ℝ) ^ s * ∑ N : {N : Subgroup U // N.Normal},
        ∑ J : Subgroup (Equiv.Perm Z), (Nat.card J : ℝ) ^ s * fusionSurvivingEpiCount U P N J := by
  let e : {H // FusionAcceptedOrbitPredicate U P H} ≃
      {H : FusionFullSubgroups U (Equiv.Perm Z) // P H.1} :=
    { toFun := fun H => ⟨⟨H.1, H.2.1⟩, H.2.2⟩
      invFun := fun H => ⟨H.1.1, H.1.2, H.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e1 := (fusionFullGoursatEquiv (U := U) (G := Equiv.Perm Z)).subtypeEquivOfSubtype'
    (p := fun H => P H.1)
  let e2 : {d : FusionFullGoursatData U (Equiv.Perm Z) //
      P (fusionFullGoursatEquiv.symm d).1} ≃
      (Σ N : {N : Subgroup U // N.Normal}, Σ J : Subgroup (Equiv.Perm Z),
        {β : GroupEpimorphism J (U ⧸ N.1) // P (fusionFullGoursatEncode N J β).1}) :=
    { toFun := fun d => ⟨d.1.1, d.1.2.1, d.1.2.2, d.2⟩
      invFun := fun d => ⟨⟨d.1, d.2.1, d.2.2.1⟩, d.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := (e.trans e1).trans e2
  rw [← finsum_comp_equiv E.symm (f := fun H : {H // FusionAcceptedOrbitPredicate U P H} =>
    (Nat.card H.1 : ℝ) ^ s)]
  have hterm : ∀ d : (Σ N : {N : Subgroup U // N.Normal}, Σ J : Subgroup (Equiv.Perm Z),
      {β : GroupEpimorphism J (U ⧸ N.1) // P (fusionFullGoursatEncode N J β).1}),
      (Nat.card (E.symm d).1 : ℝ) ^ s ≤ (Nat.card U : ℝ) ^ s * (Nat.card d.2.1 : ℝ) ^ s := by
    rintro ⟨N, J, β, hβ⟩
    have hval : (E.symm ⟨N, J, β, hβ⟩).1 =
        fusionQuotientGraph (QuotientGroup.mk' N.1) J β.1 := rfl
    rw [hval, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h := card_le_card_mul_card_map_snd (fusionQuotientGraph (QuotientGroup.mk' N.1) J β.1)
    rw [fusionQuotientGraph_complement _ (QuotientGroup.mk'_surjective N.1)] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ᶠ d : (Σ N : {N : Subgroup U // N.Normal}, Σ J : Subgroup (Equiv.Perm Z),
          {β : GroupEpimorphism J (U ⧸ N.1) // P (fusionFullGoursatEncode N J β).1}),
          (Nat.card U : ℝ) ^ s * (Nat.card d.2.1 : ℝ) ^ s := by
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      exact Finset.sum_le_sum fun d _ => hterm d
    _ = _ := by
      rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro N _
      rw [Fintype.sum_sigma, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, fusionSurvivingEpiCount,
        ← Nat.card_eq_fintype_card]
      ring

/-- The weighted form of `fusionPhysical_original_weight`. -/
theorem fusionPhysical_original_orderSum [Fintype Ω] [Fintype Z]
    (P : Subgroup (U × Equiv.Perm Z) → Prop) (hP : FusionOrbitNatural U P) (s : ℕ) :
    ∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s ≤
      ((Fintype.card Ω + Fintype.card Z).factorial : ℝ) /
        ((Fintype.card Z).factorial *
          (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm Ω))) : ℝ)) *
      ((Nat.card U : ℝ) ^ s * ∑ N : {N : Subgroup U // N.Normal},
        ∑ J : Subgroup (Equiv.Perm Z), (Nat.card J : ℝ) ^ s * fusionSurvivingEpiCount U P N J) := by
  apply (fusionOrbitFamily_orderSum_le U (FusionAcceptedOrbitPredicate U P)
    (fusionOrbitNatural_and U _ P (fusionOrbitNatural_full U) hP) s).trans
  apply mul_le_mul_of_nonneg_left (fusionAccepted_orderSum_le U P s) (by positivity)

end Orbit

/-! ### The finite menu -/

/-- `Φ ≤ Φ^q / t^{q-1} + t` for `t > 0`. -/
theorem le_pow_div_add {Φ t : ℝ} (hΦ : 0 ≤ Φ) (ht : 0 < t) {q : ℕ} (hq : 1 ≤ q) :
    Φ ≤ Φ ^ q / t ^ (q - 1) + t := by
  rcases le_or_gt Φ t with h | h
  · have : 0 ≤ Φ ^ q / t ^ (q - 1) := by positivity
    linarith
  · have := fusion_hot_weight_le ht h.le hq
    linarith

/-- The weighted hot/cold split: the hot sources against a weighted moment, and the cold
sources by the total weight. -/
theorem weighted_hot_cold_sum_le {ι : Type*} [Fintype ι]
    (c f Φ : ι → ℝ) {D t M : ℝ} (hc : ∀ i, 0 ≤ c i) (hD : 0 ≤ D) (ht : 0 < t)
    (hΦ : ∀ i, 0 ≤ Φ i) (hf : ∀ i, f i ≤ D * Φ i)
    {q : ℕ} (hq : 1 ≤ q) (hmoment : ∑ i, c i * Φ i ^ q ≤ M) :
    ∑ i, c i * f i ≤ D / t ^ (q - 1) * M + (∑ i, c i) * D * t := by
  have hpoint : ∀ i, c i * f i ≤ D / t ^ (q - 1) * (c i * Φ i ^ q) + c i * D * t := by
    intro i
    have h1 := (hf i).trans (mul_le_mul_of_nonneg_left (le_pow_div_add (hΦ i) ht hq) hD)
    have h2 := mul_le_mul_of_nonneg_left h1 (hc i)
    calc
      _ ≤ _ := h2
      _ = _ := by ring
  calc
    _ ≤ ∑ i, (D / t ^ (q - 1) * (c i * Φ i ^ q) + c i * D * t) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = D / t ^ (q - 1) * ∑ i, c i * Φ i ^ q + (∑ i, c i) * D * t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ _ := by
      have : 0 ≤ D / t ^ (q - 1) := by positivity
      have := mul_le_mul_of_nonneg_left hmoment this
      linarith

theorem orderMoment_eq_sum (s b : ℕ) :
    orderMoment s b = ∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s := by
  unfold orderMoment
  rw [finsum_eq_sum_of_fintype]

/-- The weighted form of `fusionPhysical_finite_menu_degree`. The hot moment carries the
weight `|J|^s`, and the cold multiplicity is the order moment of `S_b`. -/
theorem fusionPhysical_finite_menu_orderSum {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (b : ℕ) (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural U P) (s : ℕ)
    (Φ : {N : Subgroup U // N.Normal} → Subgroup (Equiv.Perm (Fin b)) → ℝ)
    (D t M : {N : Subgroup U // N.Normal} → ℝ)
    (q : {N : Subgroup U // N.Normal} → ℕ)
    (hD : ∀ N, 0 ≤ D N) (ht : ∀ N, 0 < t N)
    (hΦ : ∀ N J, 0 ≤ Φ N J)
    (henvelope : ∀ N J, fusionSurvivingEpiCount U P N J ≤ D N * Φ N J)
    (hq : ∀ N, 1 ≤ q N)
    (hmoment : ∀ N, (∑ J : Subgroup (Equiv.Perm (Fin b)),
      (Nat.card J : ℝ) ^ s * Φ N J ^ (q N)) ≤ M N) :
    ∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P), (Nat.card K.1 : ℝ) ^ s ≤
      ((w + b).factorial : ℝ) /
        (b.factorial * (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin w)))) : ℝ)) *
      ((Nat.card U : ℝ) ^ s * ∑ N : {N : Subgroup U // N.Normal},
        (D N / (t N) ^ (q N - 1) * M N + orderMoment s b * D N * t N)) := by
  have h := fusionPhysical_original_orderSum U P hP s
  simp only [Fintype.card_fin] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro N _
  rw [orderMoment_eq_sum]
  exact weighted_hot_cold_sum_le (fun J : Subgroup (Equiv.Perm (Fin b)) => (Nat.card J : ℝ) ^ s)
    (fusionSurvivingEpiCount U P N) (Φ N) (fun _ => by positivity)
    (hD N) (ht N) (hΦ N) (henvelope N) (hq N) (hmoment N)

end SymmetricSubgroupAsymptotics.OrderMoments

end
