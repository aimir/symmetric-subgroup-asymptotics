module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.FusionClassKernels
public import SymmetricSubgroupAsymptotics.Binary.Pair.BinaryPairZeroCutFusion

@[expose] public section

/-!
# The orbit form of the zero-cut envelope

The labelled zero-cut envelope (`BinaryPairFrame.zeroCut_original_survival_card_le`) bounds the
surviving epimorphisms `J → U/N` fibre by fibre over their composites with the base quotient
`U/N → B`, where `B = U/(T ⊔ N)` and `T` is the kernel of the top action of the pair frame. Each
fibre is a set of lifts of one epimorphism `J → B`, of size at most `L(b)`.

For classes, an accepted subgroup `H ≤ U × S_b` maps to its image `H̄ ≤ B × S_b` (`baseMap`).
The map commutes with relabelling the complement and keeps the source. The image of the subgroup
encoded by `β` is the graph of the composite `J → B` (`baseMap_encode`), and the graph determines
the composite (`graph_injective`). So the accepted subgroups with a given image come from lifts of
one epimorphism, and there are at most `L(b)` of them (`card_baseFibre_le`). The number of
`N(J)`-orbits of accepted subgroups is then at most `L(b)` times the number of orbits of subgroups
of `B × S_b` with source `J` (`classSurvivingCount_le`). The base quotient is a quotient of the
top group, which acts faithfully on the `|I|` prefix points, so the class source moment gives the
first class moment at degree `b + |I|` (`classMoment_le`). The result is the direct class bound of
one pair-frame action (`orbitFamily_classRatio_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open MulAction OrderMoments

attribute [local instance] relabelAction coordinateAction

section Fibres

variable {Ω Z : Type*} [Finite Ω] [Finite Z] (U : Subgroup (Equiv.Perm Ω))
  (P : Subgroup (U × Equiv.Perm Z) → Prop)

/-- The accepted subgroups with axis `N`, source `J` and a given value of `F` come from surviving
epimorphisms with that value. -/
theorem card_acceptedValueFibre_le {Y : Type*} (N : {N : Subgroup U // N.Normal})
    (J : Subgroup (Equiv.Perm Z)) (F : Subgroup (U × Equiv.Perm Z) → Y) (K : Y) :
    Nat.card {H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
        fusionAcceptedAxis U P H = N} // sourceMap U Z H.1.1 = J ∧ F H.1.1 = K} ≤
      Nat.card {β : GroupEpimorphism J (U ⧸ N.1) //
        P (fusionFullGoursatEncode N J β).1 ∧ F (fusionFullGoursatEncode N J β).1 = K} := by
  haveI : Finite (U ⧸ N.1) := Finite.of_surjective _ (QuotientGroup.mk'_surjective N.1)
  haveI : Finite (GroupEpimorphism J (U ⧸ N.1)) :=
    Finite.of_injective (fun β ↦ (β.1 : J → U ⧸ N.1))
      fun β γ h ↦ Subtype.ext (DFunLike.coe_injective h)
  let T := {H : {H : {H // FusionAcceptedOrbitPredicate U P H} //
    fusionAcceptedAxis U P H = N} // sourceMap U Z H.1.1 = J ∧ F H.1.1 = K}
  let g : {β : GroupEpimorphism J (U ⧸ N.1) //
      P (fusionFullGoursatEncode N J β).1 ∧ F (fusionFullGoursatEncode N J β).1 = K} → T :=
    fun β ↦ ⟨⟨⟨(fusionFullGoursatEncode N J β.1).1, (fusionFullGoursatEncode N J β.1).2, β.2.1⟩,
      Subtype.ext (by
        change (fusionQuotientGraph (QuotientGroup.mk' N.1) J β.1.1).goursatFst = N.1
        rw [fusionQuotientGraph_axis, QuotientGroup.ker_mk'])⟩,
      fusionQuotientGraph_complement (QuotientGroup.mk' N.1) (QuotientGroup.mk'_surjective N.1)
        J β.1.1, β.2.2⟩
  have hg : Function.Surjective g := by
    rintro ⟨⟨⟨H, hacc⟩, hax⟩, hJ, hK⟩
    change sourceMap U Z H = J at hJ
    change F H = K at hK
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
    refine ⟨⟨β, by rw [hβ]; exact hacc.2, by rw [hβ]; exact hK⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (Subtype.ext hβ))
  exact Nat.card_le_card_of_surjective g hg

end Fibres

namespace ZeroCutClass

/-- A graph determines its map. -/
theorem graph_injective {G B : Type*} [Group G] [Group B] (J : Subgroup G) {γ γ' : J →* B}
    (h : fusionQuotientGraph (MonoidHom.id B) J γ = fusionQuotientGraph (MonoidHom.id B) J γ') :
    γ = γ' := by
  ext j
  have hmem : ((γ j, (j : G)) : B × G) ∈ fusionQuotientGraph (MonoidHom.id B) J γ :=
    ⟨j, rfl, rfl⟩
  rw [h] at hmem
  obtain ⟨j', hj', hγ⟩ := hmem
  have hjj : j' = j := Subtype.ext hj'
  subst hjj
  exact hγ

local instance normalOfSubtype {G : Type*} [Group G] (N : {N : Subgroup G // N.Normal}) :
    N.1.Normal := N.2

variable {h : ℕ} {I : Type} [Finite I] {U : Subgroup (Equiv.Perm (Fin (2 * h)))}
    (Fr : BinaryPairFrame U I) (N : {N : Subgroup U // N.Normal})

/-- The base quotient of the zero cut. -/
abbrev Base := U ⧸ (Fr.top.ker ⊔ N.1)

/-- The image of a subgroup of `U × S_Z` over the base quotient. -/
def baseMap (Z : Type*) (H : Subgroup (U × Equiv.Perm Z)) : Subgroup (Base Fr N × Equiv.Perm Z) :=
  H.map ((QuotientGroup.mk' (Fr.top.ker ⊔ N.1)).prodMap (MonoidHom.id (Equiv.Perm Z)))

theorem baseMap_smul {Z : Type*} (σ : Equiv.Perm Z) (H : Subgroup (U × Equiv.Perm Z)) :
    baseMap Fr N Z (σ • H) = σ • baseMap Fr N Z H := by
  rw [coordinateAction_smul, coordinateAction_smul]
  unfold baseMap
  rw [Subgroup.map_map, Subgroup.map_map]
  have hc : ((QuotientGroup.mk' (Fr.top.ker ⊔ N.1)).prodMap (MonoidHom.id (Equiv.Perm Z))).comp
      (coordinateChange U Z σ).toMonoidHom =
      (coordinateChange (Base Fr N) Z σ).toMonoidHom.comp
        ((QuotientGroup.mk' (Fr.top.ker ⊔ N.1)).prodMap (MonoidHom.id (Equiv.Perm Z))) :=
    MonoidHom.ext fun _ ↦ rfl
  rw [hc]

theorem sourceMap_baseMap {Z : Type*} (H : Subgroup (U × Equiv.Perm Z)) :
    sourceMap (Base Fr N) Z (baseMap Fr N Z H) = sourceMap U Z H := by
  unfold sourceMap baseMap
  rw [Subgroup.map_map]
  have hc : (MonoidHom.snd (Base Fr N) (Equiv.Perm Z)).comp
      ((QuotientGroup.mk' (Fr.top.ker ⊔ N.1)).prodMap (MonoidHom.id (Equiv.Perm Z))) =
      MonoidHom.snd U (Equiv.Perm Z) := MonoidHom.ext fun _ ↦ rfl
  rw [hc]

/-- The image of the subgroup encoded by `β` is the graph of the composite with the base map. -/
theorem baseMap_encode {b : ℕ} (J : Subgroup (Equiv.Perm (Fin b)))
    (β : GroupEpimorphism J (U ⧸ N.1)) :
    baseMap Fr N (Fin b) (fusionFullGoursatEncode N J β).1 =
      fusionQuotientGraph (MonoidHom.id (Base Fr N)) J ((Fr.zeroCutBase N.1).comp β.1) := by
  ext ⟨c, g⟩
  constructor
  · rintro ⟨⟨u, g'⟩, ⟨j, hj, hu⟩, hx⟩
    have h1 : QuotientGroup.mk' (Fr.top.ker ⊔ N.1) u = c := congrArg Prod.fst hx
    have h2 : g' = g := congrArg Prod.snd hx
    refine ⟨j, hj.trans h2, ?_⟩
    change c = Fr.zeroCutBase N.1 (β.1 j)
    change QuotientGroup.mk' N.1 u = β.1 j at hu
    rw [← h1, ← hu]
    rfl
  · rintro ⟨j, hj, hc⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective N.1 (β.1 j)
    refine ⟨(u, g), ⟨j, hj, hu⟩, ?_⟩
    change (QuotientGroup.mk' (Fr.top.ker ⊔ N.1) u, g) = (c, g)
    change c = Fr.zeroCutBase N.1 (β.1 j) at hc
    rw [hc, ← hu]
    rfl

/-- The accepted subgroups over one image are lifts of one epimorphism to the base. -/
theorem card_baseFibre_le {b : ℕ} (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop)
    (J : Subgroup (Equiv.Perm (Fin b))) (K : Subgroup (Base Fr N × Equiv.Perm (Fin b))) :
    Nat.card {β : GroupEpimorphism J (U ⧸ N.1) // P (fusionFullGoursatEncode N J β).1 ∧
        baseMap Fr N (Fin b) (fusionFullGoursatEncode N J β).1 = K} ≤
      ⌊Fr.zeroCutLiftConstant N.1 * (2 : ℝ) ^ ((Fr.zeroCutCapacity N.1 / 2) * (b : ℝ))⌋₊ := by
  apply Nat.le_floor
  by_cases hne : Nonempty {β : GroupEpimorphism J (U ⧸ N.1) //
      P (fusionFullGoursatEncode N J β).1 ∧
        baseMap Fr N (Fin b) (fusionFullGoursatEncode N J β).1 = K}
  · obtain ⟨β₀⟩ := hne
    let γ : J →* Base Fr N := (Fr.zeroCutBase N.1).comp β₀.1.1
    have hγ : Function.Surjective γ := (Fr.zeroCutBase_surjective N.1).comp β₀.1.2
    let S : GroupEpimorphism J (U ⧸ N.1) → Prop := fun β ↦ P (fusionFullGoursatEncode N J β).1
    let ι : {β : GroupEpimorphism J (U ⧸ N.1) // P (fusionFullGoursatEncode N J β).1 ∧
        baseMap Fr N (Fin b) (fusionFullGoursatEncode N J β).1 = K} →
        {f : HomomorphicLift (Fr.zeroCutBase N.1) γ //
          FusionEpimorphismLiftSurvival (Fr.zeroCutBase N.1) S ⟨γ, hγ⟩ f} :=
      fun β ↦ ⟨⟨β.1.1, graph_injective J ((baseMap_encode Fr N J β.1).symm.trans
        (β.2.2.trans (β₀.2.2.symm.trans (baseMap_encode Fr N J β₀.1))))⟩, β.1.2, β.2.1⟩
    have hι : Function.Injective ι := by
      intro β β' hββ'
      have h1 := congrArg (fun f ↦ f.1.1) hββ'
      exact Subtype.ext (Subtype.ext h1)
    haveI : Finite (U ⧸ N.1) := Finite.of_surjective _ (QuotientGroup.mk'_surjective N.1)
    have hcard := Nat.card_le_card_of_injective ι hι
    have hbound := homomorphicLift_survival_card_le_schur_of_rank_bound 2 (Fr.zeroCutBase N.1) γ
      hγ (Fr.zeroCutModule N.1) (Fr.zeroCutModuleChart N.1) (Classical.arbitrary _)
      (FusionEpimorphismLiftSurvival (Fr.zeroCutBase N.1) S ⟨γ, hγ⟩) (b : ℝ)
      (permutationTwoGroup_sylowKernel_primeAbelianizationRank_le J γ _)
    simp only [Nat.cast_ofNat] at hbound
    have hexp : representationSchurCapacity (Fr.zeroCutModule N.1).ρ * ((b : ℝ) / 2) =
        (Fr.zeroCutCapacity N.1 / 2) * (b : ℝ) := by
      unfold BinaryPairFrame.zeroCutCapacity
      ring
    rw [hexp] at hbound
    calc
      _ ≤ (Nat.card {f : HomomorphicLift (Fr.zeroCutBase N.1) γ //
          FusionEpimorphismLiftSurvival (Fr.zeroCutBase N.1) S ⟨γ, hγ⟩ f} : ℝ) := by
        exact_mod_cast hcard
      _ ≤ _ := hbound
      _ = _ := rfl
  · rw [not_nonempty_iff] at hne
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact mul_nonneg (Fr.zeroCutLiftConstant_nonneg N.1) (by positivity)

/-- The orbit form of the zero-cut envelope. -/
theorem classSurvivingCount_le {b : ℕ} (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural U P) (J : Subgroup (Equiv.Perm (Fin b))) :
    fusionClassSurvivingCount U P hP N J ≤
      fusionLocalFactor b h (Nat.card I) (Fr.zeroCutLiftConstant N.1)
          (Fr.zeroCutGapParameter N.1) *
        sourceOrbitCount (Base Fr N) (Fin b) J := by
  have h1 := fusionClassSurvivingCount_le_of_map U P hP N J (baseMap Fr N (Fin b))
    (baseMap_smul Fr N) (sourceMap_baseMap Fr N) _
    (fun K ↦ (card_acceptedValueFibre_le U P N J (baseMap Fr N (Fin b)) K).trans
      (card_baseFibre_le Fr N P J K))
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sourceOrbitCount_nonneg _ _ J))
  rw [Fr.zeroCut_localFactor_eq N.1 b]
  exact Nat.floor_le (mul_nonneg (Fr.zeroCutLiftConstant_nonneg N.1) (by positivity))

/-- The first class moment of the source orbit counts over the base quotient. -/
theorem classMoment_le (s b : ℕ) :
    ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J * sourceOrbitCount (Base Fr N) (Fin b) J ≤
      ((b + Nat.card I).factorial : ℝ) / (b.factorial : ℝ) * classMoment s (b + Nat.card I) := by
  have h1 := classSourceMoment_le (Fr.sectionTopQuotient N.1) (Fr.sectionTopQuotient_surjective N.1)
    Fr.zeroCutTopCover Fr.zeroCutTopCover_injective s b 1
  simpa only [pow_one, one_mul] using h1

/-- The direct class bound of one pair-frame action through its zero cuts. -/
theorem orbitFamily_classRatio_le (b : ℕ) (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural U P) (s : ℕ) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (b + 2 * h) ≤
      (Nat.card U : ℝ) ^ s * ∑ᶠ N : {N : Subgroup U // N.Normal},
        classDirectKernel s b h (Nat.card I) (Fr.zeroCutLiftConstant N.1)
            (Fr.zeroCutGapParameter N.1) *
          classMomentRatio s (b + Nat.card I) :=
  fusionPhysical_direct_classRatio U b P hP s (fun _ ↦ Nat.card I)
    (fun N ↦ Fr.zeroCutLiftConstant N.1) (fun N ↦ Fr.zeroCutGapParameter N.1)
    (fun N J ↦ sourceOrbitCount (Base Fr N) (Fin b) J)
    (fun N ↦ Fr.zeroCutLiftConstant_nonneg N.1)
    (fun N J ↦ classSurvivingCount_le Fr N P hP J)
    (fun N ↦ classMoment_le Fr N s b)

end ZeroCutClass

end SymmetricSubgroupAsymptotics

end
