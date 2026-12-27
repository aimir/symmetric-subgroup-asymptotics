import SymmetricSubgroupAsymptotics.Pairs.PairedEightActualKernelSource
import SymmetricSubgroupAsymptotics.Pairs.SixPairActualNonbinaryTopSource
import SymmetricSubgroupAsymptotics.OrderMoments.SummedExceptionalOrderEngine

/-!
# Weighted complete sums of the paired-eight and six-pair kernel sources

The complete sources of the physical eight-pair actions (width `16`) and of the six-pair
actions with a nonbinary top (width `12`) are bounded quotient by quotient. On each original
normal quotient the sum over sources splits into cold sources, each bounded by a fixed
exponential, and hot sources of large kernel rank, counted together with a factorial power.

In the weighted sum the cold bounds are kept source by source and the hot count is charged
with the bound of the weight (`kernelRankHot_order_sum_le`, `binaryTarget_order_sum_le`). Summing over the
original normal quotients gives the weighted complete sums (`pairedEight_complete_order_sum_le`,
`sixPair_complete_order_sum_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.PairKernelOrderSums

open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.OrderMoments

/-- Every complete source sum is at most the complete quotient weight. -/
theorem fusionCompleteSourceSum_le_completeQuotientWeight {w b : ℕ}
    (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (J : Subgroup (Equiv.Perm (Fin b))) :
    fusionCompleteSourceSum U P J ≤ completeQuotientWeight (R := U) J := by
  unfold fusionCompleteSourceSum completeQuotientWeight completeQuotientCount
  rw [Nat.cast_sum]
  convert Finset.sum_le_sum (s := Finset.univ) (fun N _ =>
    fusionSurvivingEpiCount_le_groupEpimorphism_card U P N J) using 1 <;>
    congr 1 <;> ext N <;> simp

/-! ### Hot and cold sources on one quotient -/

/-- The weighted form of `ScalarFourCentralTopCoordinates.raw_summed_count_of_cold`. -/
theorem kernelRankHot_order_sum_le {Q T : Type} [Group Q] [Group T] [Finite Q] [Finite T]
    (A theta : ℝ) (hA : 0 ≤ A)
    (hCold : ∀ (b : ℕ) (J : Subgroup (Equiv.Perm (Fin b))),
      ¬FiniteTopKernelRankHot T (51/200) J →
      (Nat.card (GroupEpimorphism J Q) : ℝ) ≤ A * (2 : ℝ) ^ (theta * b))
    (m : ℕ) (hQ : Nat.card Q ≤ 2 ^ m) (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * (Nat.card (GroupEpimorphism J Q) : ℝ)) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * (A * (2 : ℝ) ^ (theta * b))) +
        W.bound *
          ((Nat.factorial b : ℝ) ^ (m + Nat.card T) *
            ((2 : ℝ) ^ (-((rankTail51Tilt b : ℝ) * (51 / 200) * b)) *
              (subgroupCount (b + 2 * rankTail51Tilt b) : ℝ))) :=
  W.sum_mul_le_of_hot_cold
    (fun J => (Nat.card (GroupEpimorphism J Q) : ℝ)) (fun _ => A * (2 : ℝ) ^ (theta * b))
    (fun J => FiniteTopKernelRankHot T (51/200) J) _
    (fun _ => Nat.cast_nonneg _) (fun _ => mul_nonneg hA (by positivity))
    (fun J hJ => hCold b J hJ) (finiteTopKernelRankHot51_epi_sum_le T Q m hQ b)

/-- The weighted form of `BinaryTargetRankTailSum.full_sum_le`. -/
theorem binaryTarget_order_sum_le {H : Type} [Group H] [Finite H]
    (m r : ℕ) (hr : r ≤ m) (hcard : Nat.card H = 2 ^ r) (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * (Nat.card (GroupEpimorphism J H) : ℝ)) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * (2 : ℝ) ^ (((m : ℝ) * (51 / 200)) * b)) +
        W.bound * BinaryKernelRankTailNumerics.raw 1 m b := by
  have hH : Nat.card H ≤ 2 ^ m := by
    rw [hcard]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
  refine W.sum_mul_le_of_hot_cold
    (fun J => (Nat.card (GroupEpimorphism J H) : ℝ))
    (fun _ => (2 : ℝ) ^ (((m : ℝ) * (51 / 200)) * b))
    (fun J => BinaryRankHot (51/200) J) _
    (fun _ => Nat.cast_nonneg _) (fun _ => by positivity)
    (fun J hJ => BinaryTargetRankTailSum.cold_epi_le m r hr hcard b J hJ) ?_
  refine (Finset.sum_le_sum (fun (J : Subgroup (Equiv.Perm (Fin b))) _ =>
    (show (Nat.card (GroupEpimorphism J H) : ℝ) ≤ (Nat.factorial b : ℝ) ^ m by
      exact_mod_cast groupEpimorphism_card_le_factorial_pow J hH))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (binaryRankHot51_card_le b) (by positivity)).trans_eq ?_
  unfold BinaryKernelRankTailNumerics.raw
  ring

/-- The weighted form of `FiniteTopBinaryDualKernelGeneratorEnvelope.raw_sum_le`. -/
theorem generatorEnvelope_order_sum_le {Q T : Type} [Group Q] [Group T] [Finite Q] [Finite T]
    (top : Q →* T) (htop : Function.Surjective top)
    (A : Rep.{0} (ZMod 2) T) (E : OriginalKernelModuleChart top A) {H : ℕ}
    (hgen : RepresentationGeneratedBy A.ρ.dual H)
    (hQ : Nat.card Q ≤ 2 ^ 24) (hT : Nat.card T ≤ 2 ^ 16)
    (theta : ℝ)
    (hcost : ∀ (b : ℕ) (J : Subgroup (Equiv.Perm (Fin b))),
      (Nat.card (GroupEpimorphism J T) : ℝ) *
        (2 : ℝ) ^ (((51/200 : ℝ) * H) * b) ≤
      (Nat.card (T ≃* T) : ℝ) * (2 : ℝ) ^ (theta * b))
    (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * (Nat.card (GroupEpimorphism J Q) : ℝ)) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * ((2 : ℝ) ^ (640 : ℕ) * (2 : ℝ) ^ (theta * b))) +
        W.bound * BinaryKernelRankTailNumerics.raw 1 65560 b := by
  have hh := kernelRankHot_order_sum_le (T := T) ((2 : ℝ) ^ (640 : ℕ)) theta (by positivity)
    (fun b J hJ => FiniteTopBinaryDualKernelGeneratorEnvelope.cold_card_le
      top htop A E hgen hQ hT theta hcost b J hJ) 24 hQ b W
  have ht : 24 + Nat.card T ≤ 65560 := by norm_num at hT; omega
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ W.bound_nonneg))
  change (b.factorial : ℝ) ^ (24 + Nat.card T) * _ ≤ (1 : ℝ) * (b.factorial : ℝ) ^ 65560 * _
  rw [one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀
    (by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos b) : 1 ≤ b.factorial)) ht

/-- The weighted form of `SixPairNonbinaryTopKernelEnvelope.raw_sum_le`. -/
theorem sixPairEnvelope_order_sum_le {Q T : Type} [Group Q] [Group T] [Finite Q] [Finite T]
    (top : Q →* T) (htop : Function.Surjective top)
    (A : Rep.{0} (ZMod 2) T) (E : OriginalKernelModuleChart top A)
    (hgen : RepresentationGeneratedBy A.ρ.dual 2)
    (hQ : Nat.card Q ≤ 2 ^ 16) (hT : Nat.card T ≤ 720)
    (hsocle : SocleNormalGeneratorBound T 1)
    (hZmud : ZmudFaithfulCharacterTupleInput) (lit : PreE7CharacterLiterature)
    (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * (Nat.card (GroupEpimorphism J Q) : ℝ)) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * ((2 : ℝ) ^ (234 : ℕ) * (2 : ℝ) ^ ((43/30 : ℝ) * b))) +
        W.bound * BinaryKernelRankTailNumerics.raw 1 736 b := by
  have hh := kernelRankHot_order_sum_le (T := T) ((2 : ℝ) ^ (234 : ℕ)) (43/30) (by positivity)
    (fun b J hJ => SixPairNonbinaryTopKernelEnvelope.cold_card_le
      top htop A E hgen hQ hT hsocle hZmud lit b J hJ) 16 hQ b W
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ W.bound_nonneg))
  change (b.factorial : ℝ) ^ (16 + Nat.card T) * _ ≤ (1 : ℝ) * (b.factorial : ℝ) ^ 736 * _
  rw [one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀
    (by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos b) : 1 ≤ b.factorial))
    (by omega : 16 + Nat.card T ≤ 736)

/-! ### Summing over the original normal quotients -/

/-- A weighted bound on every original normal quotient gives the weighted complete sum. -/
theorem complete_order_sum_le {G : Type} [Group G] [Finite G] (b : ℕ) (W : SourceWeight b) (K c E : ℝ)
    (hK : (Nat.card {N : Subgroup G // N.Normal} : ℝ) ≤ K) (hc : 0 ≤ c) (hE : 0 ≤ E)
    (hN : ∀ (N : Subgroup G) [N.Normal],
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * (Nat.card (GroupEpimorphism J (G ⧸ N)) : ℝ)) ≤
        (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * c) +
          W.bound * E) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := G) J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * (K * c)) +
        W.bound * (K * E) := by
  have hswap :
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := G) J) =
      ∑ N : {N : Subgroup G // N.Normal},
        ∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * (Nat.card (GroupEpimorphism J (G ⧸ N.val)) : ℝ) := by
    unfold completeQuotientWeight completeQuotientCount
    simp only [Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr (by ext N; simp)
    intro N _
    apply Finset.sum_congr (by ext J; simp)
    intro J _
    rfl
  have hX : 0 ≤ (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * c) +
      W.bound * E :=
    add_nonneg (Finset.sum_nonneg (fun J _ => mul_nonneg (W.weight_nonneg J) hc))
      (mul_nonneg W.bound_nonneg hE)
  rw [hswap]
  calc
    _ ≤ ∑ _N : {N : Subgroup G // N.Normal},
        ((∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * c) +
          W.bound * E) := by
      apply Finset.sum_le_sum
      intro N _
      letI : N.val.Normal := N.property
      exact hN N.val
    _ = (Nat.card {N : Subgroup G // N.Normal} : ℝ) *
        ((∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * c) +
          W.bound * E) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    _ ≤ K * ((∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J * c) +
          W.bound * E) :=
      mul_le_mul_of_nonneg_right hK hX
    _ = _ := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro J _
        ring
      · ring

/-! ### Physical eight-pair actions -/

section PairedEight

open PairedEightActualKernelQuotientSum
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open DegreeTwoPairedEightSharedTops OriginalKernelModuleChart
open PairedEightActualKernelModel

variable {U : Subgroup (Equiv.Perm (Fin 16))}
    (F : BinaryPairFrame U (Fin 8)) (j : Fin 24)
    (e : F.top.range ≃* (interface j).top)
    (coords : Fin 8 ≃ Fin 8)
    (hact : ∀ (p : F.top.range) (i : Fin 8), coords ((p : Equiv.Perm (Fin 8)) i) =
      (e p : Equiv.Perm (Fin 8)) (coords i))

include hact in
/-- The weighted form of `PairedEightActualKernelQuotientSum.quotient_sum_le`. -/
theorem pairedEight_quotient_order_sum_le
    (hZmud : ZmudFaithfulCharacterTupleInput) (lit : PreE7CharacterLiterature)
    (N : Subgroup U) [N.Normal] (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * (Nat.card (GroupEpimorphism J (U ⧸ N)) : ℝ)) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * ((2 : ℝ) ^ (640 : ℕ) * (2 : ℝ) ^ ((31/16 : ℝ) * b))) +
        W.bound * BinaryKernelRankTailNumerics.raw 1 65560 b := by
  let pi := top F j e
  let A := kernelModule F j e
  let E := kernelChart F j e
  have hpi : Function.Surjective pi := top_surjective F j e
  have hq : Nat.card (U ⧸ N) ≤ 2^24 :=
    (Nat.card_le_card_of_surjective (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective N)).trans (original_order_le F j e)
  have ht : Nat.card (U ⧸ (pi.ker ⊔ N)) ≤ 2^16 :=
    (Nat.card_le_card_of_surjective (sectionTop pi N hpi)
      (PairedEightOriginalResidualTopCost.residual_top_surjective j pi hpi N)).trans
        (top_order_le F j e)
  exact generatorEnvelope_order_sum_le
    (base pi N) (base_surjective pi N) (E.sectionRepresentation pi A N)
    (E.quotientChart pi A N)
    (all_original_sections_dual_generated F j e coords hact N) hq ht (31/16)
    (fun b J => PairedEightOriginalResidualTopCost.cost j pi hpi N hZmud lit b J) b W

include hact in
/-- The weighted form of `PairedEightActualKernelSource.complete_sum_le`. -/
theorem pairedEight_complete_order_sum_le
    (hZmud : ZmudFaithfulCharacterTupleInput) (lit : PreE7CharacterLiterature) (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := U) J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * ((2 : ℝ) ^ (1216 : ℕ) * (2 : ℝ) ^ ((31/16 : ℝ) * b))) +
        W.bound * BinaryKernelRankTailNumerics.raw ((2 : ℝ) ^ (576 : ℕ)) 65560 b := by
  have hU := original_order_le F j e
  have hn : (Nat.card {N : Subgroup U // N.Normal} : ℝ) ≤ (2 : ℝ) ^ (576 : ℕ) := by
    exact_mod_cast normalSubgroup_card_le_two_pow_sq 24 hU
  have h := complete_order_sum_le (G := U) b W ((2 : ℝ) ^ (576 : ℕ))
    ((2 : ℝ) ^ (640 : ℕ) * (2 : ℝ) ^ ((31/16 : ℝ) * b))
    (BinaryKernelRankTailNumerics.raw 1 65560 b) hn (by positivity)
    (by unfold BinaryKernelRankTailNumerics.raw; positivity)
    (fun N _ => pairedEight_quotient_order_sum_le F j e coords hact hZmud lit N b W)
  have hpow : (2 : ℝ) ^ (1216 : ℕ) = (2 : ℝ) ^ (576 : ℕ) * (2 : ℝ) ^ (640 : ℕ) := by
    rw [← pow_add]
  have hraw : (2 : ℝ) ^ (576 : ℕ) * BinaryKernelRankTailNumerics.raw 1 65560 b =
      BinaryKernelRankTailNumerics.raw ((2 : ℝ) ^ (576 : ℕ)) 65560 b := by
    unfold BinaryKernelRankTailNumerics.raw
    ring
  refine h.trans_eq ?_
  rw [hpow, ← hraw]
  simp only [mul_assoc]

end PairedEight

/-! ### Six-pair actions -/

section SixPair

open SixPairActualNonbinaryTopQuotientSum OriginalKernelModuleChart

variable {U : Subgroup (Equiv.Perm (Fin 12))}
    [MulAction.IsPretransitive U (Fin 12)] (F : BinaryPairFrame U (Fin 6))

include F in
/-- The weighted form of `SixPairActualNonbinaryTopQuotientSum.quotient_sum_le`. -/
theorem sixPair_quotient_order_sum_le
    (hsocle : ∀ (M : Subgroup F.top.range) [M.Normal],
      ¬IsPGroup 2 (F.top.range ⧸ M) → SocleNormalGeneratorBound (F.top.range ⧸ M) 1)
    (hZmud : ZmudFaithfulCharacterTupleInput) (lit : PreE7CharacterLiterature)
    (N : Subgroup U) [N.Normal] (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * (Nat.card (GroupEpimorphism J (U ⧸ N)) : ℝ)) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * ((2 : ℝ) ^ (234 : ℕ) * (2 : ℝ) ^ ((43/30 : ℝ) * b))) +
        W.bound * BinaryKernelRankTailNumerics.raw 1 736 b := by
  by_cases hb : IsPGroup 2 (U ⧸ N)
  · obtain ⟨r, hr⟩ := hb.exists_card_eq
    have hp : 2^r ≤ 2^5 := by
      rw [← hr]
      exact F.original_binary_quotient_card_le_thirtyTwo N hb
    have hrank : r ≤ 5 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
    refine (binaryTarget_order_sum_le 5 r hrank hr b W).trans (add_le_add ?_ ?_)
    · apply Finset.sum_le_sum
      intro J _
      apply mul_le_mul_of_nonneg_left _ (W.weight_nonneg J)
      have hp : (2 : ℝ) ^ ((((5 : ℕ) : ℝ) * (51/200)) * b) ≤ (2 : ℝ) ^ ((43/30 : ℝ) * b) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg b))
      exact hp.trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
    · apply mul_le_mul_of_nonneg_left _ W.bound_nonneg
      unfold BinaryKernelRankTailNumerics.raw
      simp only [one_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_iff.mpr (Nat.factorial_pos b))
        (by decide : 5 ≤ 736)
  · let pi := F.top.rangeRestrict
    let A := SixPairPrimitiveAllNormalB6.kernelModule F
    let E := SixPairPrimitiveAllNormalB6.originalKernelChart F
    have hpi : Function.Surjective pi := F.top.rangeRestrict_surjective
    have ht : Function.Surjective (sectionTop pi N hpi) := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (pi.ker ⊔ N) q
      exact ⟨pi g, sectionTop_apply pi N hpi g⟩
    let e := QuotientGroup.quotientKerEquivOfSurjective (sectionTop pi N hpi) ht
    have hR : ¬IsPGroup 2 (U ⧸ (pi.ker ⊔ N)) := by
      intro h
      exact hb ((E.quotientChart pi A N).isPGroup_two_of_base
        (base pi N) (E.sectionRepresentation pi A N) h)
    have hs : SocleNormalGeneratorBound (U ⧸ (pi.ker ⊔ N)) 1 :=
      CyclicSocleQuotientTools.socleBound_equiv e
        (hsocle (sectionTop pi N hpi).ker (fun h => hR (h.of_equiv e)))
    letI : MulAction.IsPretransitive F.top.range (Fin 6) := F.top_pretransitive
    have hu := transitiveSix_binary_natural_uniform_two (G := F.top.range)
    have hg := SixPairOriginalBinaryDualSections.dual_generated F hu N
    have hq : Nat.card (U ⧸ N) ≤ 2^16 :=
      (Nat.card_le_card_of_surjective (QuotientGroup.mk' N)
        (QuotientGroup.mk'_surjective N)).trans (original_order_le F)
    have htop : Nat.card (U ⧸ (pi.ker ⊔ N)) ≤ 720 :=
      (Nat.card_le_card_of_surjective (sectionTop pi N hpi) ht).trans (top_order_le F)
    exact sixPairEnvelope_order_sum_le
      (base pi N) (base_surjective pi N) (E.sectionRepresentation pi A N)
      (E.quotientChart pi A N) hg hq htop hs hZmud lit b W

/-- The weighted complete sum of a six-pair action with a nonbinary top. -/
theorem sixPair_complete_order_sum_le
    (hsocle : ∀ (M : Subgroup F.top.range) [M.Normal],
      ¬IsPGroup 2 (F.top.range ⧸ M) → SocleNormalGeneratorBound (F.top.range ⧸ M) 1)
    (hZmud : ZmudFaithfulCharacterTupleInput) (lit : PreE7CharacterLiterature) (b : ℕ) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * completeQuotientWeight (R := U) J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)),
          W.weight J * ((2 : ℝ) ^ (490 : ℕ) * (2 : ℝ) ^ ((43/30 : ℝ) * b))) +
        W.bound * BinaryKernelRankTailNumerics.raw ((2 : ℝ) ^ (256 : ℕ)) 736 b := by
  have hU : Nat.card U ≤ 2^16 := original_order_le F
  have hn : (Nat.card {N : Subgroup U // N.Normal} : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by
    exact_mod_cast normalSubgroup_card_le_two_pow_sq 16 hU
  have h := complete_order_sum_le (G := U) b W ((2 : ℝ) ^ (256 : ℕ))
    ((2 : ℝ) ^ (234 : ℕ) * (2 : ℝ) ^ ((43/30 : ℝ) * b))
    (BinaryKernelRankTailNumerics.raw 1 736 b) hn (by positivity)
    (by unfold BinaryKernelRankTailNumerics.raw; positivity)
    (fun N _ => sixPair_quotient_order_sum_le F hsocle hZmud lit N b W)
  have hpow : (2 : ℝ) ^ (490 : ℕ) = (2 : ℝ) ^ (256 : ℕ) * (2 : ℝ) ^ (234 : ℕ) := by
    rw [← pow_add]
  have hraw : (2 : ℝ) ^ (256 : ℕ) * BinaryKernelRankTailNumerics.raw 1 736 b =
      BinaryKernelRankTailNumerics.raw ((2 : ℝ) ^ (256 : ℕ)) 736 b := by
    unfold BinaryKernelRankTailNumerics.raw
    ring
  refine h.trans_eq ?_
  rw [hpow, ← hraw]
  simp only [mul_assoc]

end SixPair

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.PairKernelOrderSums

end
