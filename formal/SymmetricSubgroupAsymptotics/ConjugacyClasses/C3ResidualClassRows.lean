module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassWidthKernels
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassForwardEstimates
public import SymmetricSubgroupAsymptotics.OrderMoments.C3ResidualOrderRows

@[expose] public section

/-!
# The regular C3 residual for class sums

The class form of `C3ResidualOrderRows`. A fusion family with at most `L` accepted local subgroups
over every source `J` has class sum at most `|U|^s` times the number of normal subgroups of `U`
times `L` times the class moment at the source degree (`fusionOrbitFamily_classSum_le_of_fibre`).

For the regular `C₃` action an accepted local subgroup is a direct product, a low-rank graph, or
a high-rank graph. Over a fixed source there is at most one direct product, and at most
`2^{6b/25}` low-rank graphs, one for each surviving character. When the high branch is empty this
gives the class residual kernel (`c3Accepted_classRatio_le`) and the class forward estimate of the
accepted family (`c3AcceptedClassEstimate`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments MulAction

attribute [local instance] relabelAction coordinateAction

local instance c3SubgroupFinite {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

theorem finsum_const_card {A : Type*} [Finite A] (c : ℝ) : ∑ᶠ _ : A, c = Nat.card A * c := by
  letI := Fintype.ofFinite A
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

/-! ### Families with a uniform fibre count -/

section Fibre

variable {Ω : Type*} [Fintype Ω] (U : Subgroup (Equiv.Perm Ω)) {b : ℕ}
variable (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P)

/-- The orbit count over an axis and a source is at most the number of accepted local subgroups
over that source. -/
theorem fusionClassSurvivingCount_le_fibre (N : {N : Subgroup U // N.Normal})
    (J : Subgroup (Equiv.Perm (Fin b))) :
    fusionClassSurvivingCount U P hP N J ≤
      Nat.card {H : {H // FusionAcceptedOrbitPredicate U P H} //
        sourceMap U (Fin b) H.1 = J} := by
  classical
  letI := fusionAxisAction U P hP N
  letI := fibreAction (fun H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
      fusionAcceptedAxis U P H = N} ↦ sourceMap U (Fin b) H.1.1)
    (fusionAxis_source_smul U P hP N) J
  let Fib := {H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
    fusionAcceptedAxis U P H = N} // sourceMap U (Fin b) H.1.1 = J}
  have hcard : Nat.card Fib ≤ Nat.card {H : {H // FusionAcceptedOrbitPredicate U P H} //
      sourceMap U (Fin b) H.1 = J} :=
    Nat.card_le_card_of_injective (fun H : Fib => ⟨H.1.1, H.2⟩) (by
      intro H K h
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext (Subtype.ext h))
  unfold fusionClassSurvivingCount
  refine (orbitSum_le_finsum (fun _ ↦ zero_le_one)).trans ?_
  letI : Fintype Fib := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]
  exact_mod_cast hcard

include hP in
/-- A fusion family with at most `L` accepted local subgroups over every source. -/
theorem fusionOrbitFamily_classSum_le_of_fibre (s : ℕ) (L : ℝ)
    (hL : ∀ J : Subgroup (Equiv.Perm (Fin b)),
      (Nat.card {H : {H // FusionAcceptedOrbitPredicate U P H} //
        sourceMap U (Fin b) H.1 = J} : ℝ) ≤ L) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) ≤
      (Nat.card U : ℝ) ^ s * ((Nat.card {N : Subgroup U // N.Normal} : ℝ) * L) *
        classMoment s b := by
  have h1 := fusionOrbitFamily_classSum_le U P hP s
  have h2 : (∑ᶠ N : {N : Subgroup U // N.Normal}, ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)),
      classTerm s J * fusionClassSurvivingCount U P hP N J) ≤
      ∑ᶠ _N : {N : Subgroup U // N.Normal}, L * classMoment s b := by
    refine finsum_le_finsum_of_le fun N => ?_
    unfold classMoment
    rw [mul_finsum]
    refine finsum_le_finsum_of_le fun J => ?_
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_left ((fusionClassSurvivingCount_le_fibre U P hP N J).trans (hL J))
      (classTerm_nonneg s J)
  rw [finsum_const_card] at h2
  calc
    _ ≤ _ := h1
    _ ≤ (Nat.card U : ℝ) ^ s *
        ((Nat.card {N : Subgroup U // N.Normal} : ℝ) * (L * classMoment s b)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end Fibre

/-! ### The regular C3 action -/

theorem c3Accepted_local_cases (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (H : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)))
    (hH : FusionAcceptedOrbitPredicate ternaryRegularAction P H) :
    C3DirectAxisPredicate b P H ∨ C3TrivialLowPredicate b P H ∨
      C3TrivialHighPredicate b P H := by
  rcases ternaryRegularAction_subgroup_eq_bot_or_top H.goursatFst with haxis | haxis
  · by_cases hrank : 20 * ternaryCharacterRank
        (H.map (MonoidHom.snd ternaryRegularAction (Equiv.Perm (Fin b)))) ≤ 3 * b
    · exact Or.inr (Or.inl ⟨⟨hH.1, hH.2, hrank⟩, haxis⟩)
    · exact Or.inr (Or.inr ⟨hH, haxis, by omega⟩)
  · exact Or.inl ⟨hH, haxis⟩

theorem c3High_local_false (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (hhigh : FusionOrbitFamily ternaryRegularAction (C3TrivialHighPredicate b P) = ∅)
    (H : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)))
    (hH : C3TrivialHighPredicate b P H) : False := by
  have hm : H.map (fusionOrbitAction ternaryRegularAction) ∈
      FusionOrbitFamily ternaryRegularAction (C3TrivialHighPredicate b P) :=
    ⟨(1, ⟨H.map (fusionOrbitAction ternaryRegularAction), ⟨⟨H, hH⟩, rfl⟩⟩),
      relabelSubgroup_one _⟩
  rw [hhigh] at hm
  exact hm

/-- Over a fixed source there is at most one direct product. -/
theorem c3Direct_source_injective (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    {H K : {H // C3DirectAxisPredicate b P H}}
    (h : H.1.map (MonoidHom.snd ternaryRegularAction (Equiv.Perm (Fin b))) =
      K.1.map (MonoidHom.snd ternaryRegularAction (Equiv.Perm (Fin b)))) : H = K := by
  have h' : c3DirectAxisComplement P (c3DirectAxisPredicateEquiv b P H) =
      c3DirectAxisComplement P (c3DirectAxisPredicateEquiv b P K) := h
  exact (c3DirectAxisPredicateEquiv b P).injective (c3DirectAxisComplement_injective P h')

/-- Over a fixed source there are at most `2^{6b/25}` low-rank graphs. -/
theorem c3TrivialLow_source_card_le (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (J : Subgroup (Equiv.Perm (Fin b))) :
    (Nat.card {H : {H // C3TrivialLowPredicate b P H} //
      sourceMap ternaryRegularAction (Fin b) H.1 = J} : ℝ) ≤
        (2 : ℝ) ^ ((6 : ℝ) / 25 * b) := by
  classical
  let e := c3TrivialLowDataEquiv b P
  let F := {χ : {χ : PrimeCharacters 3 J // χ ≠ 0} //
    C3TrivialLowSurvival b P (c3PhysicalCharacterGraph J χ.1)}
  let g : {H : {H // C3TrivialLowPredicate b P H} //
      sourceMap ternaryRegularAction (Fin b) H.1 = J} →
      {d : C3TrivialCharacterData b (C3TrivialLowSurvival b P) // d.1 = J} :=
    fun H => ⟨e H.1, by
      have h := c3TrivialLowDataEquiv_symm_complement b P (e H.1)
      rw [Equiv.symm_apply_apply] at h
      rw [← h]
      exact H.2⟩
  have hg : Function.Injective g := by
    intro H K h
    exact Subtype.ext (e.injective (congrArg Subtype.val h))
  let k : F → {d : C3TrivialCharacterData b (C3TrivialLowSurvival b P) // d.1 = J} :=
    fun χ => ⟨⟨J, χ⟩, rfl⟩
  have hk : Function.Surjective k := by
    rintro ⟨⟨K, χ⟩, hK⟩
    change K = J at hK
    subst hK
    exact ⟨χ, rfl⟩
  have h1 := Nat.card_le_card_of_injective g hg
  have h2 := Nat.card_le_card_of_surjective k hk
  have h3 := c3TrivialLow_character_fibre_card_le b P J
  calc
    _ ≤ (Nat.card F : ℝ) := by exact_mod_cast h1.trans h2
    _ ≤ _ := h3

/-- Over a fixed source there are at most `1 + 2^{6b/25}` accepted local subgroups when the high
branch is empty. -/
theorem c3Accepted_source_card_le (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (hhigh : FusionOrbitFamily ternaryRegularAction (C3TrivialHighPredicate b P) = ∅)
    (J : Subgroup (Equiv.Perm (Fin b))) :
    (Nat.card {H : {H // FusionAcceptedOrbitPredicate ternaryRegularAction P H} //
      sourceMap ternaryRegularAction (Fin b) H.1 = J} : ℝ) ≤
        1 + (2 : ℝ) ^ ((6 : ℝ) / 25 * b) := by
  classical
  let A := {H : {H // FusionAcceptedOrbitPredicate ternaryRegularAction P H} //
    sourceMap ternaryRegularAction (Fin b) H.1 = J}
  let Dt := {H : {H // C3DirectAxisPredicate b P H} //
    sourceMap ternaryRegularAction (Fin b) H.1 = J}
  let Lw := {H : {H // C3TrivialLowPredicate b P H} //
    sourceMap ternaryRegularAction (Fin b) H.1 = J}
  have hcases : ∀ H : A, ¬ C3DirectAxisPredicate b P H.1.1 → C3TrivialLowPredicate b P H.1.1 := by
    intro H hd
    rcases c3Accepted_local_cases b P H.1.1 H.1.2 with h | h | h
    · exact absurd h hd
    · exact h
    · exact (c3High_local_false b P hhigh _ h).elim
  let f : A → Dt ⊕ Lw := fun H =>
    if hd : C3DirectAxisPredicate b P H.1.1 then .inl ⟨⟨H.1.1, hd⟩, H.2⟩
    else .inr ⟨⟨H.1.1, hcases H hd⟩, H.2⟩
  have hf : Function.Injective f := by
    intro H K h
    simp only [f] at h
    split_ifs at h with h1 h2 h2 <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    all_goals first
      | exact Subtype.ext (Subtype.ext (congrArg (fun x : Dt => x.1.1) h))
      | exact Subtype.ext (Subtype.ext (congrArg (fun x : Lw => x.1.1) h))
  have hDt : Nat.card Dt ≤ 1 := by
    rw [Finite.card_le_one_iff_subsingleton]
    refine ⟨fun H K => Subtype.ext ?_⟩
    apply c3Direct_source_injective b P
    exact H.2.trans K.2.symm
  have hA : Nat.card A ≤ Nat.card Dt + Nat.card Lw := by
    rw [← Nat.card_sum]
    exact Nat.card_le_card_of_injective f hf
  have hL := c3TrivialLow_source_card_le b P J
  have hAR : (Nat.card A : ℝ) ≤ (Nat.card Dt : ℝ) + Nat.card Lw := by exact_mod_cast hA
  have hDR : (Nat.card Dt : ℝ) ≤ 1 := by exact_mod_cast hDt
  change (Nat.card A : ℝ) ≤ _
  linarith

/-! ### The residual kernel and the forward estimate -/

/-- The number of normal subgroups of the regular `C₃` action. -/
def c3NormalCount : ℝ := Nat.card {N : Subgroup ternaryRegularAction // N.Normal}

/-- The class residual kernel. -/
def c3ResidualClassKernel (s b : ℕ) : ℝ :=
  classWidthColdKernel s b 3 (3 ^ s * (c3NormalCount * 2)) ((6 : ℝ) / 25)

theorem c3ResidualClassKernel_nonneg (s b : ℕ) : 0 ≤ c3ResidualClassKernel s b :=
  classWidthColdKernel_nonneg s b 3 (by unfold c3NormalCount; positivity)

theorem c3ResidualClassKernel_eventually (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ b : ℕ in atTop,
      c3ResidualClassKernel s b ≤ C * (2 : ℝ) ^ (-κ * (b : ℝ)) := by
  have hh : (halfDegree 3 : ℝ) = 1 := by norm_num [halfDegree]
  obtain ⟨C, hC, hb⟩ := classWidthColdKernel_eventually s 3
    (D := 3 ^ s * (c3NormalCount * 2)) (α := (6 : ℝ) / 25) (by unfold c3NormalCount; positivity)
    (by rw [hh]; norm_num)
  refine ⟨C, ((halfDegree 3 : ℝ) / 4 - 6 / 25) / 2, hC, by rw [hh]; norm_num, ?_⟩
  filter_upwards [hb] with b hb
  exact hb

/-- The class form of `c3Accepted_physical_orderBound`. -/
theorem c3Accepted_classRatio_le (b : ℕ)
    (P : Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural ternaryRegularAction P)
    (hhigh : FusionOrbitFamily ternaryRegularAction (C3TrivialHighPredicate b P) = ∅)
    (s : ℕ) :
    familyClassSum s (FusionOrbitFamily ternaryRegularAction
        (FusionAcceptedOrbitPredicate ternaryRegularAction P)) / classBenchmark s (b + 3) ≤
      c3ResidualClassKernel s b * classMomentRatio s b := by
  have h := fusionOrbitFamily_classSum_le_of_fibre ternaryRegularAction P hP s _
    (c3Accepted_source_card_le b P hhigh)
  rw [ternaryRegularAction_card] at h
  have hX : (1 : ℝ) ≤ (2 : ℝ) ^ ((6 : ℝ) / 25 * b) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hM : 0 ≤ classMoment s b := finsum_nonneg fun J => classTerm_nonneg s J
  have hc : (0 : ℝ) ≤ c3NormalCount := by unfold c3NormalCount; positivity
  have h' : familyClassSum s (FusionOrbitFamily ternaryRegularAction
        (FusionAcceptedOrbitPredicate ternaryRegularAction P)) ≤
      (3 : ℝ) ^ s * (c3NormalCount * (2 * (2 : ℝ) ^ ((6 : ℝ) / 25 * b))) * classMoment s b := by
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hc) (by positivity)) hM)
  have hB := classBenchmark_pos s b
  have hB' := classBenchmark_pos s (b + 3)
  calc
    _ ≤ (3 : ℝ) ^ s * (c3NormalCount * (2 * (2 : ℝ) ^ ((6 : ℝ) / 25 * b))) * classMoment s b /
        classBenchmark s (b + 3) := div_le_div_of_nonneg_right h' hB'.le
    _ = _ := by
      unfold c3ResidualClassKernel classWidthColdKernel classWidthPointingRatio classMomentRatio
      field_simp

/-- The class ratio of an accepted regular C3 family at ambient degree `n`. -/
def c3AcceptedClassRatio
    (Q : ∀ b : ℕ, Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (s n : ℕ) : ℝ :=
  if 3 ≤ n then
    familyClassSum s (FusionOrbitFamily ternaryRegularAction
      (FusionAcceptedOrbitPredicate ternaryRegularAction (Q (n - 3)))) / classBenchmark s n
  else 0

def c3ResidualClassRow (s n m : ℕ) : ℝ :=
  fusionForwardRow (fun _ : Unit => 3) (fun _ b => c3ResidualClassKernel s b) n m

/-- The class forward estimate of an accepted regular C3 family with empty high branches. -/
def c3AcceptedClassEstimate
    (Q : ∀ b : ℕ, Subgroup (ternaryRegularAction × Equiv.Perm (Fin b)) → Prop)
    (hQ : ∀ b, FusionOrbitNatural ternaryRegularAction (Q b))
    (hhigh : ∀ b, FusionOrbitFamily ternaryRegularAction (C3TrivialHighPredicate b (Q b)) = ∅)
    (s : ℕ) : ClassForwardEstimate s (c3AcceptedClassRatio Q s) :=
  ClassForwardEstimate.ofRow (c3ResidualClassRow s) 3
    (fun n m => fusionForwardRow_nonneg _ _ (fun _ b => c3ResidualClassKernel_nonneg s b) n m)
    (fun n hn => by
      have hrow := fusionForwardRow_weighted_sum (fun _ : Unit => 3)
        (fun _ b => c3ResidualClassKernel s b) (fun _ => by norm_num)
        (classMomentRatio s) n (fun _ => hn)
      simp only [Fintype.sum_unique] at hrow
      unfold c3ResidualClassRow
      rw [hrow]
      unfold c3AcceptedClassRatio
      rw [if_pos hn]
      have h := c3Accepted_classRatio_le (n - 3) (Q (n - 3)) (hQ _) (hhigh _) s
      rwa [Nat.sub_add_cancel hn] at h)
    (fusionForwardRow_decay (fun _ : Unit => 3) (fun _ b => c3ResidualClassKernel s b)
      (fun _ => by norm_num) (fun _ => c3ResidualClassKernel_eventually s))

end SymmetricSubgroupAsymptotics

end
