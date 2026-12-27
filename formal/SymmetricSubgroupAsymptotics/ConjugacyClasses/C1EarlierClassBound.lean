module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassWidthKernels
public import SymmetricSubgroupAsymptotics.OrderMoments.C1EarlierOrderBound

@[expose] public section

/-!
# The earlier C1 rows for class sums

The class form of `C1EarlierOrderBound`. The labelled inputs are unchanged: for every source `J`
the surviving epimorphisms, summed over the axes, number at most `D (b + 1) 2^{e b}`. The class
ratio is then at most the class kernel `(b + 1) B̃_s(b) / B̃_s(b + w) |U|^s D 2^{e b}` times the class
moment ratio at the source degree (`c1EarlierPhysical_owner_classBound`). No normalizer divides the
kernel. The variants with a source predicate, quotient constants, or a regular module keep the
proofs of their order forms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments

/-- The class form of `weightedC1EarlierKernel`. -/
def classC1EarlierKernel (s b : ℕ) (r : C1EarlierRow) (D : ℝ) : ℝ :=
  ((b : ℝ) + 1) * classWidthColdKernel s b (c1EarlierWidth r) D (c1EarlierExponent r)

theorem classC1EarlierKernel_nonneg (s b : ℕ) (r : C1EarlierRow) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ classC1EarlierKernel s b r D :=
  mul_nonneg (by positivity) (classWidthColdKernel_nonneg s b _ hD)

/-- The class form of `weightedC1EarlierKernel_eventually`. -/
theorem classC1EarlierKernel_eventually (s : ℕ) (r : C1EarlierRow) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      classC1EarlierKernel s b r D ≤ C * (2 : ℝ) ^ (-(1 / 36 : ℝ) * b) := by
  have hg := c1EarlierExponent_gap r
  have hgap : c1EarlierExponent r < (halfDegree (c1EarlierWidth r) : ℝ) / 4 := by linarith
  obtain ⟨C, hC, hb⟩ := classWidthColdKernel_eventually s (c1EarlierWidth r) hD hgap
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hb, eventually_shifted_natpow_mul_exponential_le 1 1
    (show (0 : ℝ) < 1 / 18 by norm_num)] with b hb hp
  have hm : -(((halfDegree (c1EarlierWidth r) : ℝ) / 4 - c1EarlierExponent r) / 2) * b ≤
      -(1 / 18 : ℝ) * b := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ b by positivity) (show
      (0 : ℝ) ≤ (halfDegree (c1EarlierWidth r) : ℝ) / 4 - c1EarlierExponent r - 1 / 9 by
        linarith)]
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm
  have hp' : ((b : ℝ) + 1) * (2 : ℝ) ^ (-(1 / 18 : ℝ) * b) ≤
      2 * (2 : ℝ) ^ (-(1 / 36 : ℝ) * b) := by
    norm_num only [pow_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hp
    convert hp using 1
  unfold classC1EarlierKernel
  calc
    _ ≤ ((b : ℝ) + 1) * (C * (2 : ℝ) ^
          (-(((halfDegree (c1EarlierWidth r) : ℝ) / 4 - c1EarlierExponent r) / 2) * b)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ ((b : ℝ) + 1) * (C * (2 : ℝ) ^ (-(1 / 18 : ℝ) * b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC.le) (by positivity)
    _ = C * (((b : ℝ) + 1) * (2 : ℝ) ^ (-(1 / 18 : ℝ) * b)) := by ring
    _ ≤ C * (2 * (2 : ℝ) ^ (-(1 / 36 : ℝ) * b)) := mul_le_mul_of_nonneg_left hp' hC.le
    _ = _ := by ring

/-- The class form of `c1EarlierPhysical_owner_orderBound`. -/
theorem c1EarlierPhysical_owner_classBound (r : C1EarlierRow)
    (U : Subgroup (Equiv.Perm (Fin (c1EarlierWidth r)))) (b : ℕ)
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural U P) (D : ℝ)
    (hsource : ∀ J : Subgroup (Equiv.Perm (Fin b)),
      (∑ᶠ N : {N : Subgroup U // N.Normal}, fusionSurvivingEpiCount U P N J) ≤
        D * ((b : ℝ) + 1) * (2 : ℝ) ^ (c1EarlierExponent r * b)) (s : ℕ) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (b + c1EarlierWidth r) ≤
      classC1EarlierKernel s b r ((Nat.card U : ℝ) ^ s * D) * classMomentRatio s b := by
  refine (fusionOrbitFamily_classRatio_le_of_epiSum U P hP s _ hsource).trans_eq ?_
  unfold classC1EarlierKernel classWidthColdKernel
  ring

/-- The class form of `c1EarlierPhysical_owner_orderBound_of_source_direct`. -/
theorem c1EarlierPhysical_owner_classBound_of_source_direct
    (r : C1EarlierRow)
    (U : Subgroup (Equiv.Perm (Fin (c1EarlierWidth r)))) (b : ℕ)
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural U P)
    (Source : Subgroup (Equiv.Perm (Fin b)) → Prop)
    (hSource : ∀ (N : {N : Subgroup U // N.Normal})
      (J : Subgroup (Equiv.Perm (Fin b))) (β : GroupEpimorphism J (U ⧸ N.1)),
      P (fusionFullGoursatEncode N J β).1 → Source J)
    (D : ℝ) (hD : 0 ≤ D)
    (hsource : ∀ J : Subgroup (Equiv.Perm (Fin b)), Source J →
      (∑ᶠ N : {N : Subgroup U // N.Normal}, fusionSurvivingEpiCount U P N J) ≤
        D * ((b : ℝ) + 1) * (2 : ℝ) ^ (c1EarlierExponent r * b)) (s : ℕ) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (b + c1EarlierWidth r) ≤
      classC1EarlierKernel s b r ((Nat.card U : ℝ) ^ s * D) * classMomentRatio s b := by
  apply c1EarlierPhysical_owner_classBound r U b P hP D _ s
  intro J
  by_cases hJ : Source J
  · exact hsource J hJ
  · have hz (N : {N : Subgroup U // N.Normal}) :
        fusionSurvivingEpiCount U P N J = 0 := by
      letI : IsEmpty { β : GroupEpimorphism J (U ⧸ N.1) //
          P (fusionFullGoursatEncode N J β).1 } :=
        ⟨fun f => hJ (hSource N J f.1 f.2)⟩
      simp only [fusionSurvivingEpiCount, Nat.card_of_isEmpty, Nat.cast_zero]
    rw [finsum_congr hz, finsum_zero]
    positivity

/-- The class form of `c1EarlierPhysical_owner_orderBound_of_quotientConstants`. -/
theorem c1EarlierPhysical_owner_classBound_of_quotientConstants (r : C1EarlierRow)
    (U : Subgroup (Equiv.Perm (Fin (c1EarlierWidth r))))
    (h : ∀ (N : Subgroup U) [N.Normal], ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b : ℕ) (J : Subgroup (Equiv.Perm (Fin b))),
        (Nat.card (GroupEpimorphism J (U ⧸ N)) : ℝ) ≤
          C * (2 : ℝ) ^ (c1EarlierExponent r * b)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : ℕ) (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop),
      FusionOrbitNatural U P → ∀ s : ℕ,
      familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
          classBenchmark s (b + c1EarlierWidth r) ≤
        classC1EarlierKernel s b r ((Nat.card U : ℝ) ^ s * D) * classMomentRatio s b := by
  choose C hC0 hC using fun N : {N : Subgroup U // N.Normal} => @h N.1 N.2
  have hsumnn : 0 ≤ ∑ N, C N := Finset.sum_nonneg (fun N _ => hC0 N)
  refine ⟨∑ N, C N, hsumnn, fun b P hP s => ?_⟩
  apply c1EarlierPhysical_owner_classBound r U b P hP _ _ s
  intro J
  rw [finsum_eq_sum_of_fintype]
  have haxis (N : {N : Subgroup U // N.Normal}) :
      fusionSurvivingEpiCount U P N J ≤ C N * (2 : ℝ) ^ (c1EarlierExponent r * b) := by
    have hsub : Nat.card { β : GroupEpimorphism J (U ⧸ N.1) //
        P (fusionFullGoursatEncode N J β).1 } ≤
        Nat.card (GroupEpimorphism J (U ⧸ N.1)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hsubR : fusionSurvivingEpiCount U P N J ≤
        (Nat.card (GroupEpimorphism J (U ⧸ N.1)) : ℝ) := by
      unfold fusionSurvivingEpiCount
      exact_mod_cast hsub
    exact hsubR.trans (hC N b J)
  have hE : (0 : ℝ) ≤ (2 : ℝ) ^ (c1EarlierExponent r * b) := by positivity
  have hb : (1 : ℝ) ≤ (b : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) b]
  calc (∑ N : {N : Subgroup U // N.Normal}, fusionSurvivingEpiCount U P N J)
      ≤ ∑ N : {N : Subgroup U // N.Normal},
          C N * (2 : ℝ) ^ (c1EarlierExponent r * b) :=
        Finset.sum_le_sum (fun N _ => haxis N)
    _ = (∑ N, C N) * (2 : ℝ) ^ (c1EarlierExponent r * b) := by rw [Finset.sum_mul]
    _ ≤ (∑ N, C N) * ((b : ℝ) + 1) * (2 : ℝ) ^ (c1EarlierExponent r * b) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE hb) hsumnn

section Regular

variable (p : ℕ) [Fact p.Prime]

/-- The class form of `c1EarlierPhysical_regular_owner_orderBound`. -/
theorem c1EarlierPhysical_regular_owner_classBound
    (r : C1EarlierRow) (U : Subgroup (Equiv.Perm (Fin (c1EarlierWidth r))))
    {B : Type} [Group B] (π : U →* B) (M : Rep (ZMod p) B) [Finite M]
    (E : OriginalKernelModuleChart π M)
    (hregular : ∀ N : {N : Subgroup U // N.Normal},
      ∃ F : (E.sectionRepresentation π M N.1).ρ.IntertwiningMap
        (Representation.leftRegular (ZMod p) (U ⧸ (π.ker ⊔ N.1))),
        Function.Injective F)
    (b : ℕ) (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural U P) (C : {N : Subgroup U // N.Normal} → ℝ)
    (hmass : ∀ (J : Subgroup (Equiv.Perm (Fin b)))
      (N : {N : Subgroup U // N.Normal}),
      (regularTopCharacterMass p J (U ⧸ (π.ker ⊔ N.1)) : ℝ) ≤
        C N * ((b : ℝ) + 1) * (2 : ℝ) ^ (c1EarlierExponent r * b)) (s : ℕ) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (b + c1EarlierWidth r) ≤
      classC1EarlierKernel s b r ((Nat.card U : ℝ) ^ s *
          (∑ᶠ N : {N : Subgroup U // N.Normal},
            (originalNormalRegularConstant p π M E N : ℝ) * C N)) *
        classMomentRatio s b := by
  apply c1EarlierPhysical_owner_classBound r U b P hP _ _ s
  intro J
  have h := originalNormal_survival_sum_le_of_mass p π M E hregular
    (fun N β => P (fusionFullGoursatEncode N J β).1) C
    (((b : ℝ) + 1) * (2 : ℝ) ^ (c1EarlierExponent r * b))
    (fun N => by simpa only [mul_assoc] using hmass J N)
  have hf : Fintype.ofFinite (Subgroup U) =
      (inferInstance : Fintype (Subgroup U)) := Subsingleton.elim _ _
  rw [hf] at h
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simpa only [fusionSurvivingEpiCount, mul_assoc] using h

/-- The class form of `c1EarlierPhysical_regular_owner_orderBound_of_source`. -/
theorem c1EarlierPhysical_regular_owner_classBound_of_source
    (r : C1EarlierRow) (U : Subgroup (Equiv.Perm (Fin (c1EarlierWidth r))))
    {B : Type} [Group B] (π : U →* B) (M : Rep (ZMod p) B) [Finite M]
    (E : OriginalKernelModuleChart π M)
    (hregular : ∀ N : {N : Subgroup U // N.Normal},
      ∃ F : (E.sectionRepresentation π M N.1).ρ.IntertwiningMap
        (Representation.leftRegular (ZMod p) (U ⧸ (π.ker ⊔ N.1))),
        Function.Injective F)
    (b : ℕ) (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural U P)
    (Source : Subgroup (Equiv.Perm (Fin b)) → Prop)
    (hSource : ∀ (N : {N : Subgroup U // N.Normal})
      (J : Subgroup (Equiv.Perm (Fin b))) (β : GroupEpimorphism J (U ⧸ N.1)),
      P (fusionFullGoursatEncode N J β).1 → Source J)
    (C : {N : Subgroup U // N.Normal} → ℝ) (hC : ∀ N, 0 ≤ C N)
    (hmass : ∀ (J : Subgroup (Equiv.Perm (Fin b))), Source J →
      ∀ N : {N : Subgroup U // N.Normal},
      (regularTopCharacterMass p J (U ⧸ (π.ker ⊔ N.1)) : ℝ) ≤
        C N * ((b : ℝ) + 1) * (2 : ℝ) ^ (c1EarlierExponent r * b)) (s : ℕ) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (b + c1EarlierWidth r) ≤
      classC1EarlierKernel s b r ((Nat.card U : ℝ) ^ s *
          (∑ᶠ N : {N : Subgroup U // N.Normal},
            (originalNormalRegularConstant p π M E N : ℝ) * C N)) *
        classMomentRatio s b := by
  apply c1EarlierPhysical_owner_classBound r U b P hP _ _ s
  intro J
  by_cases hJ : Source J
  · have h := originalNormal_survival_sum_le_of_mass p π M E hregular
      (fun N β => P (fusionFullGoursatEncode N J β).1) C
      (((b : ℝ) + 1) * (2 : ℝ) ^ (c1EarlierExponent r * b))
      (fun N => by simpa only [mul_assoc] using hmass J hJ N)
    have hf : Fintype.ofFinite (Subgroup U) =
        (inferInstance : Fintype (Subgroup U)) := Subsingleton.elim _ _
    rw [hf] at h
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    simpa only [fusionSurvivingEpiCount, mul_assoc] using h
  · have hz (N : {N : Subgroup U // N.Normal}) :
        fusionSurvivingEpiCount U P N J = 0 := by
      letI : IsEmpty {β : GroupEpimorphism J (U ⧸ N.1) //
          P (fusionFullGoursatEncode N J β).1} :=
        ⟨fun f => hJ (hSource N J f.1 f.2)⟩
      simp only [fusionSurvivingEpiCount, Nat.card_of_isEmpty, Nat.cast_zero]
    rw [finsum_congr hz, finsum_zero]
    have hD : 0 ≤ ∑ᶠ N : {N : Subgroup U // N.Normal},
        (originalNormalRegularConstant p π M E N : ℝ) * C N :=
      finsum_nonneg fun N => mul_nonneg (Nat.cast_nonneg _) (hC N)
    positivity

end Regular

end SymmetricSubgroupAsymptotics

end
