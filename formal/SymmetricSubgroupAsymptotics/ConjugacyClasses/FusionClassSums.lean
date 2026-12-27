module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassSourceMoments
public import SymmetricSubgroupAsymptotics.OrderMoments.FusionOrderSums

@[expose] public section

/-!
# Class sums of the Fusion families

The Fusion families are the subgroups of `S_{w+b}` with an orbit of action `U` on `w` points.
Their class sum is bounded by choosing one such orbit (`fusionOrbitFamily_classSum_le`):
`familyClassSum s F ≤ |U|^s ∑_N ∑_J |N(J)| |J|^s / b! · c(N, J)`.
Here `N` runs over the normal subgroups of `U`, `J` over the subgroups of `S_b`, and `c(N, J)`
(`fusionClassSurvivingCount`) is the number of orbits of the normalizer of `J` on the accepted
subgroups of `U × S_b` with axis `N` and source `J`. Neither `1/|N(U)|` nor an automorphism
count enters. Relabelling the `w` points only merges classes, so the class pointing uses the
permutations of the complement alone.

`c(N, J)` is at most the labelled count of surviving epimorphisms `J → U/N`
(`fusionClassSurvivingCount_le_epiCount`), so every labelled envelope of the order proof applies.
An equivariant map to the subgroups of `Q × S_b` with the same source and fibres of size at most
`D` gives the orbit form `c(N, J) ≤ D · sourceOrbitCount Q J`
(`fusionClassSurvivingCount_le_of_map`). The class finite menu splits the sources into hot and
cold ones as for the order sums (`fusionPhysical_finite_menu_classSum`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

open MulAction OrderMoments

attribute [local instance] relabelAction coordinateAction

/-! ### Level sets of invariant functions -/

section Levels

variable {A Y C : Type*} [Group A] [MulAction A Y] (g : Y → C)
  (hg : ∀ (a : A) y, g (a • y) = g y)

/-- A group acts on each level set of an invariant function. -/
def levelAction (c : C) : MulAction A {y // g y = c} where
  smul a y := ⟨a • y.1, (hg a y.1).trans y.2⟩
  one_smul y := Subtype.ext (one_smul A y.1)
  mul_smul a a' y := Subtype.ext (mul_smul a a' y.1)

theorem card_stabilizer_level (c : C) (y : {y // g y = c}) :
    @Nat.card (@stabilizer A {y // g y = c} _ (levelAction g hg c) y) =
      Nat.card (stabilizer A y.1) := by
  letI := levelAction g hg c
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦
    (mem_stabilizer_iff.trans Subtype.ext_iff).trans mem_stabilizer_iff.symm)

/-- An orbit sum splits over the level sets of an invariant function. -/
theorem orbitSum_split [Finite A] [Finite Y] [Finite C] (w : Y → ℝ) :
    orbitSum A w =
      ∑ᶠ c, @orbitSum A {y // g y = c} _ (levelAction g hg c) (fun y ↦ w y.1) := by
  classical
  letI := Fintype.ofFinite Y
  letI := Fintype.ofFinite C
  unfold orbitSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Fintype.sum_fiberwise g,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  letI := levelAction g hg c
  rw [finsum_eq_sum_of_fintype]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by rw [card_stabilizer_level g hg c y]

end Levels

/-! ### Invariant families of subgroups of a product -/

/-- The coordinate action on a family closed under it. -/
def subfamilyAction {G Z : Type*} [Group G] (R : Subgroup (G × Equiv.Perm Z) → Prop)
    (hR : ∀ (σ : Equiv.Perm Z) K, R K → R (σ • K)) : MulAction (Equiv.Perm Z) {K // R K} where
  smul σ K := ⟨σ • K.1, hR σ K.1 K.2⟩
  one_smul K := Subtype.ext (one_smul _ K.1)
  mul_smul σ τ K := Subtype.ext (mul_smul σ τ K.1)

theorem card_map_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (K : Subgroup G) :
    Nat.card (K.map e.toMonoidHom) = Nat.card K :=
  Subgroup.card_map_of_injective e.injective

section Fusion

variable {Ω Z : Type*} (U : Subgroup (Equiv.Perm Ω))

theorem fusionOrbitCoordinateChange_one (σ : Equiv.Perm Z) (H : Subgroup (U × Equiv.Perm Z)) :
    H.map (fusionOrbitCoordinateChange U (1, σ)).toMonoidHom = σ • H := by
  rw [coordinateAction_smul]
  congr 1

variable (P : Subgroup (U × Equiv.Perm Z) → Prop) (hP : FusionOrbitNatural U P)

include hP in
theorem fusionAccepted_smul (σ : Equiv.Perm Z) (H : Subgroup (U × Equiv.Perm Z))
    (hH : FusionAcceptedOrbitPredicate U P H) : FusionAcceptedOrbitPredicate U P (σ • H) := by
  refine ⟨?_, ?_⟩
  · have h : (MonoidHom.fst U (Equiv.Perm Z)).comp (coordinateChange U Z σ).toMonoidHom =
        MonoidHom.fst U (Equiv.Perm Z) := MonoidHom.ext fun _ ↦ rfl
    rw [coordinateAction_smul, Subgroup.map_map, h]
    exact hH.1
  · rw [← fusionOrbitCoordinateChange_one]
    exact hP (1, σ) H hH.2

include hP in
/-- The accepted subgroups, with the coordinate action. -/
def fusionAcceptedAction :
    MulAction (Equiv.Perm Z) {H // FusionAcceptedOrbitPredicate U P H} :=
  subfamilyAction _ (fusionAccepted_smul U P hP)

/-- The axis of an accepted subgroup. -/
def fusionAcceptedAxis (H : {H // FusionAcceptedOrbitPredicate U P H}) :
    {N : Subgroup U // N.Normal} :=
  fusionFullAxis ⟨H.1, H.2.1⟩

theorem fusionAcceptedAxis_smul (σ : Equiv.Perm Z) (H : {H // FusionAcceptedOrbitPredicate U P H}) :
    @fusionAcceptedAxis Ω Z U P (@HSMul.hSMul _ _ _
      (@instHSMul _ _ (fusionAcceptedAction U P hP).toSMul) σ H) =
      fusionAcceptedAxis U P H := by
  apply Subtype.ext
  change (σ • H.1).goursatFst = H.1.goursatFst
  ext u
  rw [Subgroup.mem_goursatFst, Subgroup.mem_goursatFst, mem_coordinateAction_smul]
  simp

include hP in
/-- The accepted subgroups with a given axis. -/
def fusionAxisAction (N : {N : Subgroup U // N.Normal}) :
    MulAction (Equiv.Perm Z)
      {H : {H // FusionAcceptedOrbitPredicate U P H} // fusionAcceptedAxis U P H = N} :=
  @levelAction _ _ _ _ (fusionAcceptedAction U P hP) (fusionAcceptedAxis U P)
    (fusionAcceptedAxis_smul U P hP) N

theorem fusionAxis_source_smul (N : {N : Subgroup U // N.Normal}) (σ : Equiv.Perm Z)
    (H : {H : {H // FusionAcceptedOrbitPredicate U P H} // fusionAcceptedAxis U P H = N}) :
    sourceMap U Z (@HSMul.hSMul _ _ _ (@instHSMul _ _ (fusionAxisAction U P hP N).toSMul)
      σ H).1.1 = σ • sourceMap U Z H.1.1 :=
  sourceMap_smul U Z σ H.1.1

include hP in
/-- The number of orbits of the normalizer of `J` on the accepted subgroups with axis `N` and
source `J`. -/
def fusionClassSurvivingCount (N : {N : Subgroup U // N.Normal}) (J : Subgroup (Equiv.Perm Z)) :
    ℝ :=
  @orbitSum (stabilizer (Equiv.Perm Z) J)
    {H : {H : {H // FusionAcceptedOrbitPredicate U P H} // fusionAcceptedAxis U P H = N} //
      sourceMap U Z H.1.1 = J} _
    (@fibreAction _ _ _ _ (fusionAxisAction U P hP N) _ (fun H ↦ sourceMap U Z H.1.1)
      (fusionAxis_source_smul U P hP N) J) (fun _ ↦ 1)

theorem fusionClassSurvivingCount_nonneg (N : {N : Subgroup U // N.Normal})
    (J : Subgroup (Equiv.Perm Z)) : 0 ≤ fusionClassSurvivingCount U P hP N J := by
  letI := fusionAxisAction U P hP N
  letI := fibreAction (fun H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
      fusionAcceptedAxis U P H = N} ↦ sourceMap U Z H.1.1) (fusionAxis_source_smul U P hP N) J
  exact orbitSum_nonneg fun _ ↦ zero_le_one

/-- Choosing one orbit of action `U`: the class sum of the Fusion family is at most
`|U|^s ∑_N ∑_J |N(J)| |J|^s / b! · c(N, J)`. -/
theorem fusionOrbitFamily_classSum_le [Fintype Ω] [Fintype Z] (s : ℕ) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) ≤
      (Nat.card U : ℝ) ^ s * ∑ᶠ N : {N : Subgroup U // N.Normal}, ∑ᶠ J : Subgroup (Equiv.Perm Z),
        classTerm s J * fusionClassSurvivingCount U P hP N J := by
  classical
  haveI := finite_subgroup (G := U × Equiv.Perm Z)
  haveI := finite_subgroup (G := Equiv.Perm Z)
  haveI := finite_subgroup (G := U)
  letI := fusionAcceptedAction U P hP
  set F := FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P) with hFdef
  -- Step 1: class pointing.
  have hclosed : ∀ (σ : Equiv.Perm (Ω ⊕ Z)) H, H ∈ F → relabelSubgroup σ H ∈ F := by
    rintro σ H ⟨⟨τ, K⟩, rfl⟩
    exact ⟨(σ * τ, K), (relabelSubgroup_mul σ τ K.1).symm⟩
  have hstep1 : familyClassSum s F ≤
      orbitSum (Equiv.Perm Z) (fun H : {H // FusionAcceptedOrbitPredicate U P H} ↦
        (Nat.card H.1 : ℝ) ^ s) := by
    let f : {H // FusionAcceptedOrbitPredicate U P H} → Subgroup (Equiv.Perm (Ω ⊕ Z)) :=
      fun H ↦ H.1.map (fusionOrbitAction U)
    have hfP : ∀ H, f H ∈ F := fun H ↦
      ⟨(1, ⟨H.1.map (fusionOrbitAction U), ⟨H, rfl⟩⟩), relabelSubgroup_one _⟩
    have hcover : ∀ K, K ∈ F → ∃ H σ, relabelSubgroup σ (f H) = K := by
      rintro K ⟨⟨σ, K', hK⟩, rfl⟩
      obtain ⟨H', rfl⟩ := hK
      exact ⟨H', σ, rfl⟩
    have hf : ∀ (a : Equiv.Perm Z) (H : {H // FusionAcceptedOrbitPredicate U P H}),
        ∃ σ, f (a • H) = relabelSubgroup σ (f H) := by
      intro a H
      refine ⟨fusionPointingSymmetryMap U (1, a), ?_⟩
      change (a • H.1).map (fusionOrbitAction U) = _
      rw [← fusionOrbitCoordinateChange_one]
      exact fusionOrbitAction_map_coordinateChange U (1, a) H.1
    have hw : ∀ (a : Equiv.Perm Z) (H : {H // FusionAcceptedOrbitPredicate U P H}),
        (Nat.card (a • H).1 : ℝ) ^ s = (Nat.card H.1 : ℝ) ^ s := by
      intro a H
      change (Nat.card ↥(a • H.1) : ℝ) ^ s = _
      rw [coordinateAction_smul, card_map_mulEquiv]
    have hle : ∀ H : {H // FusionAcceptedOrbitPredicate U P H},
        (Nat.card (f H) : ℝ) ^ s ≤ (Nat.card H.1 : ℝ) ^ s := fun H ↦ by
      rw [Subgroup.card_map_of_injective (fusionOrbitAction_injective U)]
    have h := familyClassSum_le_orbitSum s (· ∈ F) hclosed f hfP hcover hf hw
      (fun _ ↦ by positivity) hle
    simpa only [Set.setOf_mem_eq] using h
  -- Step 2: split by the axis.
  rw [orbitSum_split (fusionAcceptedAxis U P) (fusionAcceptedAxis_smul U P hP)] at hstep1
  refine hstep1.trans ?_
  rw [mul_finsum]
  refine finsum_le_finsum_of_le fun N ↦ ?_
  -- Step 3: the fibration over the source.
  letI := fusionAxisAction U P hP N
  change orbitSum (Equiv.Perm Z) (fun H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
      fusionAcceptedAxis U P H = N} ↦ (Nat.card H.1.1 : ℝ) ^ s) ≤ _
  rw [orbitSum_fibration (fun H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
      fusionAcceptedAxis U P H = N} ↦ sourceMap U Z H.1.1) (fusionAxis_source_smul U P hP N),
    mul_finsum]
  refine finsum_le_finsum_of_le fun J ↦ ?_
  letI := fibreAction (fun H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
      fusionAcceptedAxis U P H = N} ↦ sourceMap U Z H.1.1) (fusionAxis_source_smul U P hP N) J
  -- Step 4: orders.
  have hfib : orbitSum (stabilizer (Equiv.Perm Z) J)
      (fun H : {H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
        fusionAcceptedAxis U P H = N} // sourceMap U Z H.1.1 = J} ↦ (Nat.card H.1.1.1 : ℝ) ^ s) ≤
      ((Nat.card U : ℝ) ^ s * (Nat.card J : ℝ) ^ s) * fusionClassSurvivingCount U P hP N J := by
    unfold fusionClassSurvivingCount
    rw [← orbitSum_const_mul]
    refine orbitSum_mono fun H ↦ ?_
    rw [mul_one, ← mul_pow]
    have h1 := card_le_card_mul_card_map_snd H.1.1.1
    have h2 : H.1.1.1.map (MonoidHom.snd U (Equiv.Perm Z)) = J := H.2
    rw [h2] at h1
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h1) s
  unfold classTerm
  rw [card_stabilizer_relabel]
  calc
    _ ≤ (Nat.card (Subgroup.normalizer (J : Set (Equiv.Perm Z))) : ℝ) /
          Nat.card (Equiv.Perm Z) *
        (((Nat.card U : ℝ) ^ s * (Nat.card J : ℝ) ^ s) * fusionClassSurvivingCount U P hP N J) :=
      mul_le_mul_of_nonneg_left hfib (by positivity)
    _ = _ := by ring

/-- The orbit count is at most the labelled count of surviving epimorphisms. -/
theorem fusionClassSurvivingCount_le_epiCount [Finite Ω] [Finite Z]
    (N : {N : Subgroup U // N.Normal}) (J : Subgroup (Equiv.Perm Z)) :
    fusionClassSurvivingCount U P hP N J ≤ fusionSurvivingEpiCount U P N J := by
  classical
  haveI := finite_subgroup (G := U × Equiv.Perm Z)
  haveI : Finite (U ⧸ N.1) := Finite.of_surjective _ (QuotientGroup.mk'_surjective N.1)
  haveI : Finite (GroupEpimorphism J (U ⧸ N.1)) :=
    Finite.of_injective (fun β ↦ (β.1 : J → U ⧸ N.1))
      fun β γ h ↦ Subtype.ext (DFunLike.coe_injective h)
  letI := fusionAxisAction U P hP N
  letI := fibreAction (fun H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
      fusionAcceptedAxis U P H = N} ↦ sourceMap U Z H.1.1) (fusionAxis_source_smul U P hP N) J
  let Fib := {H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
    fusionAcceptedAxis U P H = N} // sourceMap U Z H.1.1 = J}
  let g : {β : GroupEpimorphism J (U ⧸ N.1) // P (fusionFullGoursatEncode N J β).1} → Fib :=
    fun β ↦ ⟨⟨⟨(fusionFullGoursatEncode N J β.1).1, (fusionFullGoursatEncode N J β.1).2, β.2⟩,
      Subtype.ext (by
        change (fusionQuotientGraph (QuotientGroup.mk' N.1) J β.1.1).goursatFst = N.1
        rw [fusionQuotientGraph_axis, QuotientGroup.ker_mk'])⟩,
      fusionQuotientGraph_complement (QuotientGroup.mk' N.1) (QuotientGroup.mk'_surjective N.1)
        J β.1.1⟩
  have hg : Function.Surjective g := by
    rintro ⟨⟨⟨H, hacc⟩, hax⟩, hJ⟩
    change sourceMap U Z H = J at hJ
    subst hJ
    have hN : H.goursatFst = (QuotientGroup.mk' N.1).ker := by
      rw [QuotientGroup.ker_mk']
      exact congrArg Subtype.val hax
    let H' : FusionPointedSubgroups (QuotientGroup.mk' N.1) (Equiv.Perm Z) := ⟨H, hacc.1, hN⟩
    have hrec := fusionActualEpimorphism_recovers (QuotientGroup.mk' N.1) H'
    let β : GroupEpimorphism (sourceMap U Z H) (U ⧸ N.1) :=
      ⟨fusionActualEpimorphism (QuotientGroup.mk' N.1) H',
        fusionActualEpimorphism_surjective _ (QuotientGroup.mk'_surjective N.1) H'⟩
    have hβ : (fusionFullGoursatEncode N (sourceMap U Z H) β).1 = H := hrec
    refine ⟨⟨β, by rw [hβ]; exact hacc.2⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (Subtype.ext hβ))
  have hcard : Nat.card Fib ≤ Nat.card {β : GroupEpimorphism J (U ⧸ N.1) //
      P (fusionFullGoursatEncode N J β).1} := Nat.card_le_card_of_surjective g hg
  unfold fusionClassSurvivingCount fusionSurvivingEpiCount
  refine (orbitSum_le_finsum (fun _ ↦ zero_le_one)).trans ?_
  letI : Fintype Fib := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]
  exact_mod_cast hcard

/-- The orbit form of an envelope: an equivariant map to the subgroups of `Q × S_b` that keeps
the source, with fibres of size at most `D` on the accepted subgroups of axis `N`. -/
theorem fusionClassSurvivingCount_le_of_map [Finite Ω] [Finite Z] {Q : Type*} [Group Q]
    [Finite Q] (N : {N : Subgroup U // N.Normal}) (J : Subgroup (Equiv.Perm Z))
    (F : Subgroup (U × Equiv.Perm Z) → Subgroup (Q × Equiv.Perm Z))
    (hF : ∀ (σ : Equiv.Perm Z) H, F (σ • H) = σ • F H)
    (hsrc : ∀ H, sourceMap Q Z (F H) = sourceMap U Z H) (D : ℕ)
    (hD : ∀ K, Nat.card {H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
      fusionAcceptedAxis U P H = N} // sourceMap U Z H.1.1 = J ∧ F H.1.1 = K} ≤ D) :
    fusionClassSurvivingCount U P hP N J ≤ D * sourceOrbitCount Q Z J := by
  classical
  haveI := finite_subgroup (G := U × Equiv.Perm Z)
  haveI := finite_subgroup (G := Q × Equiv.Perm Z)
  letI := fusionAxisAction U P hP N
  letI := fibreAction (fun H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
      fusionAcceptedAxis U P H = N} ↦ sourceMap U Z H.1.1) (fusionAxis_source_smul U P hP N) J
  letI := fibreAction (sourceMap Q Z) (sourceMap_smul Q Z) J
  let Fib := {H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
    fusionAcceptedAxis U P H = N} // sourceMap U Z H.1.1 = J}
  let FibQ := {K : Subgroup (Q × Equiv.Perm Z) // sourceMap Q Z K = J}
  let f : Fib → FibQ := fun H ↦ ⟨F H.1.1.1, (hsrc _).trans H.2⟩
  have hf : ∀ (a : stabilizer (Equiv.Perm Z) J) H, f (a • H) = MonoidHom.id _ a • f H := by
    intro a H
    exact Subtype.ext (hF a.1 H.1.1.1)
  have hfib : ∀ K : FibQ, Nat.card {H // f H = K} ≤ D := by
    intro K
    refine le_trans (Nat.card_le_card_of_injective
      (fun H : {H // f H = K} ↦ (⟨H.1.1, H.1.2, congrArg Subtype.val H.2⟩ :
        {H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
          fusionAcceptedAxis U P H = N} // sourceMap U Z H.1.1 = J ∧ F H.1.1 = K.1}))
      fun H H' h ↦ by
        have h' := congrArg Subtype.val h
        simp only at h'
        exact Subtype.ext (Subtype.ext h')) (hD K.1)
  have h := orbitSum_le_of_equivariant (MonoidHom.id _) Function.injective_id f hf D hfib
    (w := fun _ ↦ (1 : ℝ)) (w' := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  have hpos : (0 : ℝ) < Nat.card (stabilizer (Equiv.Perm Z) J) := by exact_mod_cast Nat.card_pos
  rw [mul_div_assoc, div_self hpos.ne', mul_one] at h
  exact h

/-- The class finite menu: per axis, an envelope `c(N, J) ≤ D_N Φ_N(J)`, a threshold `t_N`, and a
class moment of `Φ_N^{q_N}`. -/
theorem fusionPhysical_finite_menu_classSum {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (b : ℕ) (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P)
    (s : ℕ) (Φ : {N : Subgroup U // N.Normal} → Subgroup (Equiv.Perm (Fin b)) → ℝ)
    (D t M : {N : Subgroup U // N.Normal} → ℝ) (q : {N : Subgroup U // N.Normal} → ℕ)
    (hD : ∀ N, 0 ≤ D N) (ht : ∀ N, 0 < t N) (hΦ : ∀ N J, 0 ≤ Φ N J)
    (henvelope : ∀ N J, fusionClassSurvivingCount U P hP N J ≤ D N * Φ N J)
    (hq : ∀ N, 1 ≤ q N)
    (hmoment : ∀ N, (∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J * Φ N J ^ q N) ≤ M N) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) ≤
      (Nat.card U : ℝ) ^ s * ∑ᶠ N : {N : Subgroup U // N.Normal},
        (D N / t N ^ (q N - 1) * M N + classMoment s b * D N * t N) := by
  classical
  haveI := finite_subgroup (G := Equiv.Perm (Fin b))
  letI : Fintype (Subgroup (Equiv.Perm (Fin b))) := Fintype.ofFinite _
  refine (fusionOrbitFamily_classSum_le U P hP s).trans ?_
  refine mul_le_mul_of_nonneg_left (finsum_le_finsum_of_le fun N ↦ ?_) (by positivity)
  have hm := hmoment N
  rw [finsum_eq_sum_of_fintype] at hm ⊢
  have hcm : classMoment s b = ∑ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J := by
    unfold classMoment
    rw [finsum_eq_sum_of_fintype]
  rw [hcm]
  exact weighted_hot_cold_sum_le (fun J ↦ classTerm s J)
    (fusionClassSurvivingCount U P hP N) (Φ N) (fun J ↦ classTerm_nonneg s J) (hD N) (ht N)
    (hΦ N) (henvelope N) (hq N) hm

end Fusion

end SymmetricSubgroupAsymptotics

end
