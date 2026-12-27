import SymmetricSubgroupAsymptotics.Assembly.CFSGSufficientC3AlignedOwnersDirect
import SymmetricSubgroupAsymptotics.OrderMoments.C1EarlierOrderBound
import SymmetricSubgroupAsymptotics.OrderMoments.OrderForwardAlgebra

/-!
# The high C3 structural owners weighted by order

The weighted form of the high C3 structural-owner continuation. The refined aligned cover
of `C3PhysicalStructuralOwnerSet` is unchanged. Each refined cell keeps its earlier row
(ternary p-group of width nine or twenty-seven, natural `A4`, degree six, prime base, or
binary nine), with the same per-complement inputs, now through the weighted earlier engine
`c1EarlierPhysical_owner_orderBound`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open OrderFrontierClosure TernaryA4InvariantSubmodules

/-! ### Weighted local rows -/

/-- The weighted form of `C3HighAlignedLocalRow`. -/
def C3HighAlignedOrderRow (s : ℕ) (j : C3HighAlignedFirstOwnerIndex) : Prop :=
  ∃ g : ℕ → ℝ, (∀ b, 0 ≤ g b) ∧
    (∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ᶠ b : ℕ in atTop, g b ≤ C * (2 : ℝ) ^ (-κ * (b : ℝ))) ∧
    ∀ (n : ℕ) (hn : c3HighAlignedFirstOwnerWidth j ≤ n),
      familyOrderSum s (FusionWidthCanonicalFamily
        (c3HighAlignedFirstOwnerAction j) hn
        (c3HighAlignedFirstOwnerPredicate j
          (n - c3HighAlignedFirstOwnerWidth j))) / weightedBenchmark s n ≤
        g (n - c3HighAlignedFirstOwnerWidth j) *
          orderMomentRatio s (n - c3HighAlignedFirstOwnerWidth j)

/-- The weighted form of `C3HighAlignedLocalRow.of_kernel`. -/
theorem C3HighAlignedOrderRow.of_kernel (s : ℕ) (j : C3HighAlignedFirstOwnerIndex)
    (r : C1EarlierRow) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ (n : ℕ) (hn : c3HighAlignedFirstOwnerWidth j ≤ n),
      familyOrderSum s (FusionWidthCanonicalFamily
        (c3HighAlignedFirstOwnerAction j) hn
        (c3HighAlignedFirstOwnerPredicate j
          (n - c3HighAlignedFirstOwnerWidth j))) / weightedBenchmark s n ≤
        weightedC1EarlierKernel s (n - c3HighAlignedFirstOwnerWidth j) r D
            (Nat.card (Subgroup.normalizer
              (c3HighAlignedFirstOwnerAction j :
                Set (Equiv.Perm (Fin (c3HighAlignedFirstOwnerWidth j))))) : ℝ) *
          orderMomentRatio s (n - c3HighAlignedFirstOwnerWidth j)) :
    C3HighAlignedOrderRow s j := by
  have ha : (0 : ℝ) < (Nat.card (Subgroup.normalizer
      (c3HighAlignedFirstOwnerAction j :
        Set (Equiv.Perm (Fin (c3HighAlignedFirstOwnerWidth j))))) : ℝ) := by
    exact_mod_cast Nat.card_pos
  obtain ⟨C, hC, hev⟩ := weightedC1EarlierKernel_eventually s r hD ha
  exact ⟨fun b => weightedC1EarlierKernel s b r D _,
    fun b => weightedC1EarlierKernel_nonneg s b r hD ha,
    ⟨C, 1 / 36, hC, by norm_num, hev⟩, h⟩

/-- The natural-`A4` aligned cell is empty, so its weighted row is zero. -/
theorem c3HighAligned_naturalA4_orderRow (s : ℕ) (j : C3HighAlignedFirstOwnerIndex)
    (hkind : c3PhysicalOwnerKindEquiv j.1.2.1 = C3PhysicalOwnerKind.naturalA4) :
    C3HighAlignedOrderRow s j := by
  refine ⟨fun _ => 0, fun _ => le_rfl,
    ⟨1, 1, one_pos, one_pos, Filter.Eventually.of_forall fun b => by
      show (0 : ℝ) ≤ 1 * (2 : ℝ) ^ (-1 * (b : ℝ))
      positivity⟩, fun n hn => ?_⟩
  have h := c3HighAligned_naturalA4_family_card_eq_zero j hkind n hn
  haveI := Finite.card_eq_zero_iff.mp h
  have hz : familyOrderSum s (FusionWidthCanonicalFamily
      (c3HighAlignedFirstOwnerAction j) hn
      (c3HighAlignedFirstOwnerPredicate j (n - c3HighAlignedFirstOwnerWidth j))) = 0 :=
    finsum_of_isEmpty _
  rw [hz]
  simp

/-! ### Degree six -/

/-- The weighted form of `c3HighAligned_degreeSix_local_bound_of_sufficientHead`. -/
theorem c3HighAligned_degreeSix_orderRow_of_sufficientHead
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (hKP : KovacsPraegerAbelianizationBound) (s : ℕ)
    (j : C3HighAlignedFirstOwnerIndex)
    (hkind : c3PhysicalOwnerKindEquiv j.1.2.1 =
      C3PhysicalOwnerKind.degreeSix) :
    C3HighAlignedOrderRow s j := by
  rcases j with ⟨⟨d, owner, i⟩, hj⟩
  have hcard := hj.2
  rw [hkind] at hcard
  change Nat.card (Fin d.width) = 6 at hcard
  simp only [Nat.card_fin] at hcard
  cases d with
  | three => simp [C3HighWidthLabel.width] at hcard
  | four => simp [C3HighWidthLabel.width] at hcard
  | nine => simp [C3HighWidthLabel.width] at hcard
  | twelve => simp [C3HighWidthLabel.width] at hcard
  | twentySeven => simp [C3HighWidthLabel.width] at hcard
  | six =>
      let U : Subgroup (Equiv.Perm (Fin 6)) := i.representative
      letI : MulAction.IsPretransitive U (Fin 6) :=
        Non2TransitiveActionClass.representative_pretransitive i
      obtain ⟨D, hD, hphys⟩ := c1EarlierPhysical_owner_orderBound_of_quotientConstants
        .degreeSix U
        (degreeSix_alignedAction_quotientConstants_of_sufficientHead hindex published8 hKP U hj.1)
      refine C3HighAlignedOrderRow.of_kernel s _ .degreeSix ((Nat.card U : ℝ) ^ s * D)
        (mul_nonneg (by positivity) hD) fun n hn => ?_
      have hbn : n - 6 + c1EarlierWidth .degreeSix = n := Nat.sub_add_cancel hn
      have hmain := hphys (n - 6)
        (c3HighFirstOwnerPredicate ⟨C3HighWidthLabel.six, owner, i⟩ (n - 6))
        (c3HighFirstOwnerPredicate_natural ⟨C3HighWidthLabel.six, owner, i⟩ (n - 6)) s
      rw [hbn] at hmain
      rw [familyOrderSum_widthCanonical]
      exact hmain

/-! ### Degree twelve -/

/-- The weighted form of `C1TernaryPrimeBaseOwnerWitness.physical_owner_bound_internal_top`. -/
theorem primeBase_physical_owner_orderBound
    (U : Subgroup (Equiv.Perm (Fin 12)))
    (W : C1TernaryPrimeBaseOwnerWitness U)
    (b : ℕ) (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop)
    (hP : FusionOrbitNatural U P) (s : ℕ) :
    familyOrderSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        weightedBenchmark s (b + 12) ≤
      weightedC1EarlierKernel s b .degreeTwelve ((Nat.card U : ℝ) ^ s *
        (∑ᶠ N : {N : Subgroup U // N.Normal},
          (originalNormalRegularConstant 3 W.top W.baseModule W.baseChart N : ℝ) *
            max 1 (Nat.card (A4 ≃* A4) : ℝ)))
        (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin 12)))) : ℝ) *
        orderMomentRatio s b := by
  letI : Finite W.baseImage :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Finite ↥W.baseModule := by
    change Finite W.baseImage
    infer_instance
  apply c1EarlierPhysical_regular_owner_orderBound (p := 3) .degreeTwelve U
    W.top W.baseModule W.baseChart (fun N => by
      letI : N.1.Normal := N.2
      exact W.quotient_regular_embedding N.1) b P hP
    (fun _ ↦ max 1 (Nat.card (A4 ≃* A4) : ℝ)) _ s
  intro J N
  letI : N.1.Normal := N.2
  have hC : (0 : ℝ) ≤ max 1 (Nat.card (A4 ≃* A4) : ℝ) := by positivity
  have hm := a4Quotient_regularTopCharacterMass_le_of_third
    (W.originalNormalA4QuotientMap N.1) b (max 1 (Nat.card (A4 ≃* A4) : ℝ)) hC
    (a4QuotientTopEpiInput_internal b J (W.originalNormalA4QuotientMap N.1))
    (a4QuotientKernelThirdInput_internal b J
      (U ⧸ (W.top.ker ⊔ N.1)))
  have hinflate :
      max 1 (Nat.card (A4 ≃* A4) : ℝ) * (2 : ℝ) ^ (((16 : ℝ) / 15) * b) ≤
        max 1 (Nat.card (A4 ≃* A4) : ℝ) * ((b : ℝ) + 1) *
          (2 : ℝ) ^ (((16 : ℝ) / 15) * b) := by
    apply mul_le_mul_of_nonneg_right
    · nlinarith [hC, (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    · positivity
  simp only [c1EarlierExponent]
  exact hm.trans hinflate

attribute [-instance] SymmetricSubgroupAsymptotics.originalNormalFintype in
/-- The weighted form of
`C1BinaryNineTopOwnerWitness.physical_owner_bound_ternaryTop_of_sufficientHead`. -/
theorem binaryNine_physical_owner_orderBound_of_sufficientHead
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound)
    (U : Subgroup (Equiv.Perm (Fin 12)))
    (W : C1BinaryNineTopOwnerWitness U (Fin 12))
    (hregular : ∀ N : {N : Subgroup U // N.Normal},
      ∃ F : (W.originalKernelChart.sectionRepresentation
          W.projection W.baseRepresentation N.1).ρ.IntertwiningMap
        (Representation.leftRegular (ZMod 2)
          (U ⧸ (W.projection.ker ⊔ N.1))), Function.Injective F) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : ℕ) (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop),
      FusionOrbitNatural U P →
      (∀ (N : {N : Subgroup U // N.Normal})
        (J : Subgroup (Equiv.Perm (Fin b))) (β : GroupEpimorphism J (U ⧸ N.1)),
        P (fusionFullGoursatEncode N J β).1 → C1DegreeNineSourcePattern J) → ∀ s : ℕ,
      familyOrderSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
          weightedBenchmark s (b + 12) ≤
        weightedC1EarlierKernel s b .degreeTwelveMixed ((Nat.card U : ℝ) ^ s * D)
          (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin 12)))) : ℝ) *
          orderMomentRatio s b := by

  letI := W.label_finite
  obtain ⟨C, hC, hEpi⟩ := degreeNine_rankBudget_quotientEpimorphism_le_binary
    W.labelImage W.label_card W.labelImage_isPGroup
  refine ⟨∑ᶠ N : {N : Subgroup U // N.Normal},
      (originalNormalRegularConstant 2 W.projection W.baseRepresentation
        W.originalKernelChart N : ℝ) * C,
    finsum_nonneg (fun N => mul_nonneg (Nat.cast_nonneg _) hC), ?_⟩
  intro b P hP hSource s
  letI : Finite ↥W.baseRepresentation := by
    change Finite W.BaseVector
    infer_instance
  apply c1EarlierPhysical_regular_owner_orderBound_of_source (p := 2)
    .degreeTwelveMixed U W.projection W.baseRepresentation W.originalKernelChart
    hregular b P hP C1DegreeNineSourcePattern hSource (fun _ => C) (fun _ => hC) _ s
  intro J hJ N
  letI : N.1.Normal := N.2
  have hbudget := hJ.rankBudget_of_sufficientHead hChief hindex published8 h18 J
  have htop : (Nat.card (GroupEpimorphism J (U ⧸ (W.projection.ker ⊔ N.1))) : ℝ) ≤
      C * (2 : ℝ) ^ (((8 : ℝ) / 9) * b) :=
    hEpi (W.labelAxisTop N.1) (W.labelAxisTop_surjective N.1) b J hbudget
  have hmass : (regularTopCharacterMass 2 J (U ⧸ (W.projection.ker ⊔ N.1)) : ℝ) ≤
      (Nat.card (GroupEpimorphism J (U ⧸ (W.projection.ker ⊔ N.1))) : ℝ) *
        (2 : ℝ) ^ (b / 2) := by
    exact_mod_cast regularTopCharacterMass_le_of_rank 2 (J := J)
      (B := U ⧸ (W.projection.ker ⊔ N.1)) (b / 2) (fun β => by
        have h := epimorphismKernel_binaryCharacterRank_le_half J β.1
        simpa only [Nat.card_fin] using! h)
  calc
    (regularTopCharacterMass 2 J (U ⧸ (W.projection.ker ⊔ N.1)) : ℝ) ≤
        (Nat.card (GroupEpimorphism J (U ⧸ (W.projection.ker ⊔ N.1))) : ℝ) *
          (2 : ℝ) ^ (b / 2) := hmass
    _ ≤ (C * (2 : ℝ) ^ (((8 : ℝ) / 9) * b)) * (2 : ℝ) ^ (((1 : ℝ) / 2) * b) :=
      mul_le_mul htop (binaryKernelPower_le_half b) (by positivity)
        (mul_nonneg hC (by positivity))
    _ = C * (2 : ℝ) ^ (((25 : ℝ) / 18) * b) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring
    _ ≤ C * ((b : ℝ) + 1) * (2 : ℝ) ^ (c1EarlierExponent .degreeTwelveMixed * b) := by
      simp only [c1EarlierExponent]
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (((25 : ℝ) / 18) * b) := by positivity
      nlinarith [mul_nonneg hC hp, (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]

/-- The weighted form of `degreeTwelve_alignedAction_primeBase_or_binaryNine_of_sufficientHead`. -/
theorem degreeTwelve_alignedAction_primeBase_or_binaryNine_orderBound_of_sufficientHead
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound)
    (U : Subgroup (Equiv.Perm (Fin 12))) [MulAction.IsPretransitive U (Fin 12)]
    (hU : C3HighAlignedAction U) :
    IsC1TernaryPrimeBaseOwner U ∨
      ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : ℕ) (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop),
        FusionOrbitNatural U P →
        (∀ (N : {N : Subgroup U // N.Normal})
          (J : Subgroup (Equiv.Perm (Fin b))) (β : GroupEpimorphism J (U ⧸ N.1)),
          P (fusionFullGoursatEncode N J β).1 → C1DegreeNineSourcePattern J) → ∀ s : ℕ,
        familyOrderSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
            weightedBenchmark s (b + 12) ≤
          weightedC1EarlierKernel s b .degreeTwelveMixed ((Nat.card U : ℝ) ^ s * D)
            (Nat.card (Subgroup.normalizer (U : Set (Equiv.Perm (Fin 12)))) : ℝ) *
            orderMomentRatio s b := by
  obtain ⟨N0, hN0, hHigh, hEarlier⟩ := hU
  letI := hN0
  have hHigh' : 3 * Nat.card (Fin 12) <
      20 * Module.finrank (ZMod 3) (primeRelativeCharacters 3 N0) := by
    simpa using! hHigh
  obtain ⟨ω₀, D, c, horient, hc, hTopRank, hRank⟩ :=
    degreeTwelve_high_imprimitive_top_geometry_of_sufficientHead
      hChief hWeight hindex published8 h18
      (A := U) (Ω := Fin 12) N0
      (hEarlier.degreeTwelve_imprimitive_of_sufficientHead hindex (by simp)) (by simp) hHigh'
  letI : Fintype D.Points := Fintype.ofFinite D.Points
  letI : ∀ x : D.Points, Fintype (originalBlockFibre D.map x) :=
    fun x => Fintype.ofFinite (originalBlockFibre D.map x)
  rcases horient with h34 | h43
  · exact Or.inl (D.degreeTwelve_primeBase_owner N0 h34.1 h34.2.2 hRank hTopRank)
  · have hCard : ∀ x : D.Points, Nat.card (originalBlockFibre D.map x) = 4 := by
      intro x
      rw [D.originalBlockFibre_card_eq x, h43.1]
    let e : ∀ x : D.Points, Fin 4 ≃ originalBlockFibre D.map x :=
      fun x => (Finite.equivFinOfCardEq (hCard x)).symm
    let W := D.fourByThree_nineTopOwnerWitness N0 c h43.2.1 h43.2.2 hc hTopRank hRank e
    exact Or.inr
      (binaryNine_physical_owner_orderBound_of_sufficientHead hChief hindex published8 h18
        U W (fun N => by
          letI : N.1.Normal := N.2
          exact D.fourByThree_nineTopOwnerWitness_regular N0 c h43.2.1 h43.2.2 hc
            hTopRank hRank e N.1))

/-- The weighted form of `c3HighAligned_degreeTwelve_local_bound_of_sufficientHead`. -/
theorem c3HighAligned_degreeTwelve_orderRow_of_sufficientHead
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s : ℕ)
    (j : C3HighAlignedFirstOwnerIndex)
    (hkind : c3PhysicalOwnerKindEquiv j.1.2.1 =
      C3PhysicalOwnerKind.degreeTwelve) :
    C3HighAlignedOrderRow s j := by
  rcases j with ⟨⟨d, owner, i⟩, hj⟩
  have hcard := hj.2
  rw [hkind] at hcard
  change Nat.card (Fin d.width) = 12 at hcard
  simp only [Nat.card_fin] at hcard
  cases d with
  | three => simp [C3HighWidthLabel.width] at hcard
  | four => simp [C3HighWidthLabel.width] at hcard
  | six => simp [C3HighWidthLabel.width] at hcard
  | nine => simp [C3HighWidthLabel.width] at hcard
  | twentySeven => simp [C3HighWidthLabel.width] at hcard
  | twelve =>
      let U : Subgroup (Equiv.Perm (Fin 12)) := i.representative
      letI : MulAction.IsPretransitive U (Fin 12) :=
        Non2TransitiveActionClass.representative_pretransitive i
      rcases degreeTwelve_alignedAction_primeBase_or_binaryNine_orderBound_of_sufficientHead
          hChief hWeight hindex published8 h18 U hj.1 with hPrime | ⟨Dc, hDc, hphys⟩
      · obtain ⟨W⟩ := hPrime
        refine C3HighAlignedOrderRow.of_kernel s _ .degreeTwelve
          ((Nat.card U : ℝ) ^ s * (∑ᶠ N : {N : Subgroup U // N.Normal},
            (originalNormalRegularConstant 3 W.top W.baseModule W.baseChart N : ℝ) *
              max 1 (Nat.card (A4 ≃* A4) : ℝ)))
          (mul_nonneg (by positivity) (finsum_nonneg (fun N => mul_nonneg
            (Nat.cast_nonneg _) (le_trans zero_le_one (le_max_left _ _))))) fun n hn => ?_
        have hbn : n - 12 + 12 = n := Nat.sub_add_cancel hn
        have hmain := primeBase_physical_owner_orderBound U W (n - 12)
          (c3HighFirstOwnerPredicate ⟨C3HighWidthLabel.twelve, owner, i⟩ (n - 12))
          (c3HighFirstOwnerPredicate_natural ⟨C3HighWidthLabel.twelve, owner, i⟩ (n - 12)) s
        rw [hbn] at hmain
        rw [familyOrderSum_widthCanonical]
        exact hmain
      · refine C3HighAlignedOrderRow.of_kernel s _ .degreeTwelveMixed
          ((Nat.card U : ℝ) ^ s * Dc) (mul_nonneg (by positivity) hDc) fun n hn => ?_
        have hbn : n - 12 + 12 = n := Nat.sub_add_cancel hn
        have hmain := hphys (n - 12)
          (c3HighFirstOwnerPredicate ⟨C3HighWidthLabel.twelve, owner, i⟩ (n - 12))
          (c3HighFirstOwnerPredicate_natural ⟨C3HighWidthLabel.twelve, owner, i⟩ (n - 12))
          (fun N J β hP => c3HighFirstOwnerPredicate_sourcePattern
            ⟨C3HighWidthLabel.twelve, owner, i⟩
            (by simp [c3HighFirstOwnerWidth, C3HighWidthLabel.width]) (n - 12) N J β hP) s
        rw [hbn] at hmain
        rw [familyOrderSum_widthCanonical]
        exact hmain


attribute [-instance] SymmetricSubgroupAsymptotics.originalNormalFintype in
/-- The weighted form of `c3HighAligned_degreeNine_ternaryPGroup_localRow_of_sufficientHead`. -/
theorem c3HighAligned_degreeNine_orderRow_of_sufficientHead
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s : ℕ)
    (j : C3HighAlignedFirstOwnerIndex)
    (hkind : c3PhysicalOwnerKindEquiv j.1.2.1 =
      C3PhysicalOwnerKind.ternaryPGroup)
    (hwidth : c3HighAlignedFirstOwnerWidth j = 9) :
    C3HighAlignedOrderRow s j := by
  rcases j with ⟨⟨d, owner, i⟩, hj⟩
  cases d with
  | three => simp [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
      C3HighWidthLabel.width] at hwidth
  | four => simp [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
      C3HighWidthLabel.width] at hwidth
  | six => simp [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
      C3HighWidthLabel.width] at hwidth
  | twelve => simp [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
      C3HighWidthLabel.width] at hwidth
  | twentySeven => simp [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
      C3HighWidthLabel.width] at hwidth
  | nine =>
      let U : Subgroup (Equiv.Perm (Fin 9)) := i.representative
      letI : MulAction.IsPretransitive U (Fin 9) := by
        simpa only [U, C3HighWidthLabel.width] using!
          (Non2TransitiveActionClass.representative_pretransitive i)
      have hU : IsPGroup 3 U := by
        have h := hj.2
        rw [hkind] at h
        simpa only [U, C3PhysicalOwnerKind.property,
          c3HighFirstOwnerAction, c3HighFirstOwnerWidth,
          C3HighWidthLabel.width] using! h
      obtain ⟨constant, hconstant, hquotient⟩ :=
        degreeNine_rankBudget_quotientEpimorphism_le_binary
          U (by simp) hU
      let D : ℝ :=
        Nat.card {N : Subgroup U // N.Normal} * constant
      have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) hconstant
      refine C3HighAlignedOrderRow.of_kernel s _ .degreeNine ((Nat.card U : ℝ) ^ s * D)
        (mul_nonneg (by positivity) hD) fun n hn => ?_
      let b := n - 9
      have hphysical :
          familyOrderSum s (FusionOrbitFamily U
            (FusionAcceptedOrbitPredicate U
              (c3HighFirstOwnerPredicate
                ⟨C3HighWidthLabel.nine, owner, i⟩ b))) /
              weightedBenchmark s (b + 9) ≤
            weightedC1EarlierKernel s b .degreeNine ((Nat.card U : ℝ) ^ s * D)
                (Nat.card (Subgroup.normalizer
                  (U : Set (Equiv.Perm (Fin 9)))) : ℝ) *
              orderMomentRatio s b := by
        apply c1EarlierPhysical_owner_orderBound_of_source_direct .degreeNine
          U b
          (c3HighFirstOwnerPredicate
            ⟨C3HighWidthLabel.nine, owner, i⟩ b)
          (c3HighFirstOwnerPredicate_natural
            ⟨C3HighWidthLabel.nine, owner, i⟩ b)
          C1DegreeNineRankBudget
          (fun N J beta hP =>
            (c3HighFirstOwnerPredicate_sourcePattern
              ⟨C3HighWidthLabel.nine, owner, i⟩
              (by simp [c3HighFirstOwnerWidth, C3HighWidthLabel.width])
              b N J beta hP).rankBudget_of_sufficientHead hChief hindex published8 h18 J)
          D hD _ s
        intro J hJ
        rw [finsum_eq_sum_of_fintype]
        have haxis (N : {N : Subgroup U // N.Normal}) :
            fusionSurvivingEpiCount U
                (c3HighFirstOwnerPredicate
                  ⟨C3HighWidthLabel.nine, owner, i⟩ b) N J ≤
              constant * (2 : ℝ) ^ (((8 : ℝ) / 9) * b) := by
          have hsub : Nat.card {beta : GroupEpimorphism J
              (U ⧸ N.1) //
              c3HighFirstOwnerPredicate
                ⟨C3HighWidthLabel.nine, owner, i⟩ b
                (fusionFullGoursatEncode N J beta).1} ≤
              Nat.card (GroupEpimorphism J (U ⧸ N.1)) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          have hsubR : fusionSurvivingEpiCount U
              (c3HighFirstOwnerPredicate
                ⟨C3HighWidthLabel.nine, owner, i⟩ b) N J ≤
                (Nat.card (GroupEpimorphism J
                  (U ⧸ N.1)) : ℝ) := by
            unfold fusionSurvivingEpiCount
            exact_mod_cast hsub
          exact hsubR.trans
            (hquotient (QuotientGroup.mk' N.1)
              (QuotientGroup.mk'_surjective N.1) b J hJ)
        calc
          (∑ N : {N : Subgroup U // N.Normal},
              fusionSurvivingEpiCount U
                (c3HighFirstOwnerPredicate
                  ⟨C3HighWidthLabel.nine, owner, i⟩ b) N J) ≤
              ∑ _N : {N : Subgroup U // N.Normal},
                constant * (2 : ℝ) ^ (((8 : ℝ) / 9) * b) :=
            Finset.sum_le_sum (fun N _ => haxis N)
          _ = D * (2 : ℝ) ^ (((8 : ℝ) / 9) * b) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              Fintype.card_eq_nat_card]
            dsimp only [D]
            ring
          _ ≤ D * ((b : ℝ) + 1) *
              (2 : ℝ) ^ (((8 : ℝ) / 9) * b) := by
            have hb : (1 : ℝ) ≤ (b : ℝ) + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) b]
            calc
              D * (2 : ℝ) ^ (((8 : ℝ) / 9) * b) =
                  (D * 1) * (2 : ℝ) ^ (((8 : ℝ) / 9) * b) := by ring
              _ ≤ (D * ((b : ℝ) + 1)) *
                  (2 : ℝ) ^ (((8 : ℝ) / 9) * b) := by gcongr
              _ = _ := by ring
          _ = D * ((b : ℝ) + 1) *
              (2 : ℝ) ^ (c1EarlierExponent .degreeNine * b) := by rfl
      rw [familyOrderSum_widthCanonical]
      have hbn : b + 9 = n := Nat.sub_add_cancel (by
        simpa [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
          C3HighWidthLabel.width] using! hn)
      rw [hbn] at hphysical
      simpa only [U, c3HighAlignedFirstOwnerAction,
        c3HighAlignedFirstOwnerWidth, c3HighAlignedFirstOwnerPredicate,
        c3HighFirstOwnerAction, c3HighFirstOwnerWidth,
        C3HighWidthLabel.width, b, familyOrderSum] using! hphysical

/-- The weighted form of `c3HighAligned_degreeTwentySeven_ternaryPGroup_localRow`. -/
theorem c3HighAligned_degreeTwentySeven_orderRow
    (s : ℕ) (j : C3HighAlignedFirstOwnerIndex)
    (hkind : c3PhysicalOwnerKindEquiv j.1.2.1 =
      C3PhysicalOwnerKind.ternaryPGroup)
    (hwidth : c3HighAlignedFirstOwnerWidth j = 27) :
    C3HighAlignedOrderRow s j := by
  rcases j with ⟨⟨d, owner, i⟩, hj⟩
  cases d with
  | three => simp [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
      C3HighWidthLabel.width] at hwidth
  | four => simp [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
      C3HighWidthLabel.width] at hwidth
  | six => simp [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
      C3HighWidthLabel.width] at hwidth
  | nine => simp [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
      C3HighWidthLabel.width] at hwidth
  | twelve => simp [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
      C3HighWidthLabel.width] at hwidth
  | twentySeven =>
      let U : Subgroup (Equiv.Perm (Fin 27)) := i.representative
      letI : MulAction.IsPretransitive U (Fin 27) := by
        simpa only [U, C3HighWidthLabel.width] using
          (Non2TransitiveActionClass.representative_pretransitive i)
      have hU : IsPGroup 3 U := by
        have h := hj.2
        rw [hkind] at h
        simpa only [U, C3PhysicalOwnerKind.property,
          c3HighFirstOwnerAction, c3HighFirstOwnerWidth,
          C3HighWidthLabel.width] using h
      obtain ⟨constant, hconstant, hquotient⟩ :=
        degreeTwentySeven_quotientEpimorphism_le_binary
          U (by simp) hU
      let D : ℝ :=
        Nat.card {N : Subgroup U // N.Normal} * constant
      have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) hconstant
      apply C3HighAlignedOrderRow.of_kernel s
        ⟨⟨C3HighWidthLabel.twentySeven, owner, i⟩, hj⟩
        .degreeTwentySeven ((Nat.card U : ℝ) ^ s * D) (mul_nonneg (by positivity) hD)
      intro n hn
      let b := n - 27
      have hphysical :
          familyOrderSum s (FusionOrbitFamily U
            (FusionAcceptedOrbitPredicate U
              (c3HighFirstOwnerPredicate
                ⟨C3HighWidthLabel.twentySeven, owner, i⟩ b))) /
              weightedBenchmark s (b + 27) ≤
            weightedC1EarlierKernel s b .degreeTwentySeven ((Nat.card U : ℝ) ^ s * D)
                (Nat.card (Subgroup.normalizer
                  (U : Set (Equiv.Perm (Fin 27)))) : ℝ) *
              orderMomentRatio s b := by
        apply c1EarlierPhysical_owner_orderBound .degreeTwentySeven
          U b
          (c3HighFirstOwnerPredicate
            ⟨C3HighWidthLabel.twentySeven, owner, i⟩ b)
          (c3HighFirstOwnerPredicate_natural
            ⟨C3HighWidthLabel.twentySeven, owner, i⟩ b) D _ s
        intro J
        rw [finsum_eq_sum_of_fintype]
        have haxis (N : {N : Subgroup U // N.Normal}) :
            fusionSurvivingEpiCount U
                (c3HighFirstOwnerPredicate
                  ⟨C3HighWidthLabel.twentySeven, owner, i⟩ b) N J ≤
              constant * (2 : ℝ) ^ (((8 : ℝ) / 3) * b) := by
          have hsub : Nat.card {beta : GroupEpimorphism J
              (U ⧸ N.1) //
              c3HighFirstOwnerPredicate
                ⟨C3HighWidthLabel.twentySeven, owner, i⟩ b
                (fusionFullGoursatEncode N J beta).1} ≤
              Nat.card (GroupEpimorphism J (U ⧸ N.1)) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          have hsubR : fusionSurvivingEpiCount U
              (c3HighFirstOwnerPredicate
                ⟨C3HighWidthLabel.twentySeven, owner, i⟩ b) N J ≤
                (Nat.card (GroupEpimorphism J
                  (U ⧸ N.1)) : ℝ) := by
            unfold fusionSurvivingEpiCount
            exact_mod_cast hsub
          exact hsubR.trans
            (hquotient (QuotientGroup.mk' N.1)
              (QuotientGroup.mk'_surjective N.1) b J)
        calc
          (∑ N : {N : Subgroup U // N.Normal},
              fusionSurvivingEpiCount U
                (c3HighFirstOwnerPredicate
                  ⟨C3HighWidthLabel.twentySeven, owner, i⟩ b) N J) ≤
              ∑ _N : {N : Subgroup U // N.Normal},
                constant * (2 : ℝ) ^ (((8 : ℝ) / 3) * b) :=
            Finset.sum_le_sum (fun N _ => haxis N)
          _ = D * (2 : ℝ) ^ (((8 : ℝ) / 3) * b) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              Fintype.card_eq_nat_card]
            dsimp only [D]
            ring
          _ ≤ D * ((b : ℝ) + 1) *
              (2 : ℝ) ^ (((8 : ℝ) / 3) * b) := by
            have hb : (1 : ℝ) ≤ (b : ℝ) + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) b]
            calc
              D * (2 : ℝ) ^ (((8 : ℝ) / 3) * b) =
                  (D * 1) * (2 : ℝ) ^ (((8 : ℝ) / 3) * b) := by ring
              _ ≤ (D * ((b : ℝ) + 1)) *
                  (2 : ℝ) ^ (((8 : ℝ) / 3) * b) := by gcongr
              _ = _ := by ring
          _ = D * ((b : ℝ) + 1) *
              (2 : ℝ) ^ (c1EarlierExponent .degreeTwentySeven * b) := by rfl
      rw [familyOrderSum_widthCanonical]
      have hbn : b + 27 = n := Nat.sub_add_cancel (by
        simpa [c3HighAlignedFirstOwnerWidth, c3HighFirstOwnerWidth,
          C3HighWidthLabel.width] using hn)
      rw [hbn] at hphysical
      simpa only [U, c3HighAlignedFirstOwnerAction,
        c3HighAlignedFirstOwnerWidth, c3HighAlignedFirstOwnerPredicate,
        c3HighFirstOwnerAction, c3HighFirstOwnerWidth,
        C3HighWidthLabel.width, b, familyOrderSum] using hphysical

/-- The weighted form of `c3HighAligned_ternaryPGroup_localRow_of_sufficientHead`. -/
theorem c3HighAligned_ternaryPGroup_orderRow_of_sufficientHead
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s : ℕ)
    (j : C3HighAlignedFirstOwnerIndex)
    (hk : c3PhysicalOwnerKindEquiv j.1.2.1 =
      C3PhysicalOwnerKind.ternaryPGroup)
    (hw : c3HighAlignedFirstOwnerWidth j ≠ 3) :
    C3HighAlignedOrderRow s j := by
  rcases j with ⟨⟨d, owner, i⟩, hj⟩
  have hU := hj.2
  rw [hk] at hU
  letI := Non2TransitiveActionClass.representative_pretransitive i
  cases d with
  | three => exact absurd rfl hw
  | four =>
      let U : Subgroup (Equiv.Perm (Fin 4)) := i.representative
      letI : MulAction.IsPretransitive U (Fin 4) :=
        Non2TransitiveActionClass.representative_pretransitive i
      exact absurd (by decide : 2 ∣ 4)
        (transitive_ternaryPGroup_width_not_even U hU (by decide))
  | six =>
      let U : Subgroup (Equiv.Perm (Fin 6)) := i.representative
      letI : MulAction.IsPretransitive U (Fin 6) :=
        Non2TransitiveActionClass.representative_pretransitive i
      exact absurd (by decide : 2 ∣ 6)
        (transitive_ternaryPGroup_width_not_even U hU (by decide))
  | twelve =>
      let U : Subgroup (Equiv.Perm (Fin 12)) := i.representative
      letI : MulAction.IsPretransitive U (Fin 12) :=
        Non2TransitiveActionClass.representative_pretransitive i
      exact absurd (by decide : 2 ∣ 12)
        (transitive_ternaryPGroup_width_not_even U hU (by decide))
  | nine =>
      exact c3HighAligned_degreeNine_orderRow_of_sufficientHead hChief hindex published8 h18 s
        ⟨⟨C3HighWidthLabel.nine, owner, i⟩, hj⟩ hk rfl
  | twentySeven =>
      exact c3HighAligned_degreeTwentySeven_orderRow s
        ⟨⟨C3HighWidthLabel.twentySeven, owner, i⟩, hj⟩ hk rfl

/-- Exhaustion: every refined aligned cell reaches one of the ternary
p-group, natural-`A4`, degree-six, prime-base or binary-nine rows. -/
theorem c3HighRefinedAligned_orderRow_of_sufficientHead
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound)
    (hKP : KovacsPraegerAbelianizationBound) (s : ℕ)
    (j : C3HighRefinedAlignedIndex) :
    C3HighAlignedOrderRow s j.1 := by
  obtain ⟨j, hj⟩ := j
  cases hk : c3PhysicalOwnerKindEquiv j.1.2.1 with
  | ternaryPGroup =>
      exact c3HighAligned_ternaryPGroup_orderRow_of_sufficientHead hChief hindex published8 h18 s j hk
        (fun hw => hj ⟨hw, hk⟩)
  | naturalA4 => exact c3HighAligned_naturalA4_orderRow s j hk
  | degreeSix =>
      exact c3HighAligned_degreeSix_orderRow_of_sufficientHead hindex published8 hKP s j hk
  | degreeTwelve =>
      exact c3HighAligned_degreeTwelve_orderRow_of_sufficientHead hChief hWeight hindex
        published8 h18 s j hk

/-! ### The forward estimate -/

/-- The weighted ratio of the high C3 structural-owner sector. -/
def c3StructuralOwnerOrderRatio (s n : ℕ) : ℝ :=
  familyOrderSum s (C3PhysicalStructuralOwnerSet n) / weightedBenchmark s n

/-- The weighted form of `c3PhysicalStructuralOwnerRatio_le_refinedForwardRow_of_sufficientHead`. -/
theorem c3StructuralOwnerOrderRatio_le_row_of_sufficientHead
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound) (s : ℕ)
    (f : C3HighRefinedAlignedIndex → ℕ → ℝ)
    (hlocal : ∀ (j : C3HighRefinedAlignedIndex) (n : ℕ)
      (hn : c3HighAlignedFirstOwnerWidth j.1 ≤ n),
      familyOrderSum s (FusionWidthCanonicalFamily
        (c3HighAlignedFirstOwnerAction j.1) hn
        (c3HighAlignedFirstOwnerPredicate j.1
          (n - c3HighAlignedFirstOwnerWidth j.1))) / weightedBenchmark s n ≤
        f j (n - c3HighAlignedFirstOwnerWidth j.1) *
          orderMomentRatio s (n - c3HighAlignedFirstOwnerWidth j.1))
    (n : ℕ) (hn : 27 ≤ n) :
    c3StructuralOwnerOrderRatio s n ≤
      ∑ b ∈ Finset.range n, fusionForwardRow c3HighRefinedWidth f n b * orderMomentRatio s b := by
  let widthLe : ∀ j : C3HighRefinedAlignedIndex, c3HighRefinedWidth j ≤ n :=
    fun j => c3HighAlignedFirstOwnerWidth_le_of_twentySeven_le n hn j.1
  have hcover := familyOrderSum_union_le s (C3PhysicalStructuralOwnerSet n)
    (fun j : C3HighRefinedAlignedIndex =>
      FusionWidthCanonicalFamily (c3HighAlignedFirstOwnerAction j.1) (widthLe j)
        (c3HighAlignedFirstOwnerPredicate j.1 (n - c3HighAlignedFirstOwnerWidth j.1)))
    (c3PhysicalStructuralOwner_refinedAlignedCover_of_sufficientHead
      hChief hWeight hindex published8 h18 n hn)
  have hrow := fusionForwardRow_weighted_sum c3HighRefinedWidth f c3HighRefinedWidth_pos
    (orderMomentRatio s) n widthLe
  unfold c3StructuralOwnerOrderRatio
  rw [hrow]
  calc
    _ ≤ (∑ j : C3HighRefinedAlignedIndex,
          familyOrderSum s (FusionWidthCanonicalFamily (c3HighAlignedFirstOwnerAction j.1)
            (widthLe j) (c3HighAlignedFirstOwnerPredicate j.1
              (n - c3HighAlignedFirstOwnerWidth j.1)))) / weightedBenchmark s n :=
      div_le_div_of_nonneg_right hcover (weightedBenchmark_pos s n).le
    _ = ∑ j : C3HighRefinedAlignedIndex,
          familyOrderSum s (FusionWidthCanonicalFamily (c3HighAlignedFirstOwnerAction j.1)
            (widthLe j) (c3HighAlignedFirstOwnerPredicate j.1
              (n - c3HighAlignedFirstOwnerWidth j.1))) / weightedBenchmark s n :=
      Finset.sum_div _ _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => hlocal j n (widthLe j)

/-- The weighted forward estimate of the high C3 structural-owner sector. -/
def c3StructuralOwnerOrderEstimate
    (hChief : PrimitiveTernaryChiefWeightBound (fun r => r / 3))
    (hWeight : PrimitiveTernaryThreeTenthsWeightBound)
    (hindex : PrimitiveSocleRawStructure.SufficientSimpleIndexBounds)
    (published8 : Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeEightCanonicalCatalogue.PublishedClassification)
    (h18 : DegreeEighteenTernaryHeadBound)
    (hKP : KovacsPraegerAbelianizationBound) (s : ℕ) :
    OrderForwardEstimate s (c3StructuralOwnerOrderRatio s) :=
  let hrow := c3HighRefinedAligned_orderRow_of_sufficientHead hChief hWeight hindex
    published8 h18 hKP s
  OrderForwardEstimate.ofRow
    (fusionForwardRow c3HighRefinedWidth (fun j => Classical.choose (hrow j))) 27
    (fun n b => fusionForwardRow_nonneg _ _ (fun j => (Classical.choose_spec (hrow j)).1) n b)
    (fun n hn => c3StructuralOwnerOrderRatio_le_row_of_sufficientHead hChief hWeight hindex
      published8 h18 s _ (fun j => (Classical.choose_spec (hrow j)).2.2) n hn)
    (fusionForwardRow_decay c3HighRefinedWidth _ c3HighRefinedWidth_pos
      (fun j => (Classical.choose_spec (hrow j)).2.1))

end SymmetricSubgroupAsymptotics.OrderMoments
