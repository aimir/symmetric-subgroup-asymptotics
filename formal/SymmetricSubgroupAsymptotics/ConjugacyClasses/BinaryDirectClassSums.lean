module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ClassMenuRecurrence
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryDegreeEightOrderDirect
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryDegree16OrderDirect
public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryOrbitOrderSum

@[expose] public section

/-!
# Class sums of the finite binary direct families

The class recurrences of the four finite binary menus of the binary error family: the
order-weighted direct families of degree eight and sixteen, the finite prefix degrees `1024` and
`2048`, and the small pair degrees `32` through `512`. Each runs through
`ClassMenu.menu_classRecurrence` with the labelled envelopes and the order moments of every power
that the order chain proves for its entries (`selection_orderMoment_le` and the two
`orderMoment_pow_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.BinaryDirectClassSums

open OrderMoments ClassMenu

local instance normalOfSubtype {G : Type*} [Group G] (N : {N : Subgroup G // N.Normal}) :
    N.1.Normal := N.2

/-- The order moments of every power for a partial selection of order-weighted entries. -/
theorem selection_orderMoment_le {h : ℕ} {U : Subgroup (Equiv.Perm (Fin (2 * h)))}
    (C : OrderPartialSelection U) (N : {N : Subgroup U // N.Normal}) (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * C.toPartial.momentWeight N J ^ q) ≤
      orderMoment s (b + q * C.toPartial.prefixDegree N) := by
  by_cases hN : C.Active N.1
  · have hm := (C.entry N hN).orderMoment_le s b q
    have hw : ∀ J : Subgroup (Equiv.Perm (Fin b)),
        C.toPartial.momentWeight N J = (C.entry N hN).momentWeight J := by
      intro J
      change (if hN' : C.Active N.1 then (C.entry N hN').momentWeight J else 0) = _
      rw [dif_pos hN]
    have hp : C.toPartial.prefixDegree N = (C.entry N hN).prefixDegree := by
      change (if hN' : C.Active N.1 then (C.entry N hN').prefixDegree else 0) = _
      rw [dif_pos hN]
    simp only [hw, hp]
    exact hm
  · have hw : ∀ J : Subgroup (Equiv.Perm (Fin b)), C.toPartial.momentWeight N J = 0 := by
      intro J
      change (if hN' : C.Active N.1 then (C.entry N hN').momentWeight J else 0) = _
      rw [dif_neg hN]
    have hp : C.toPartial.prefixDegree N = 0 := by
      change (if hN' : C.Active N.1 then (C.entry N hN').prefixDegree else 0) = _
      rw [dif_neg hN]
    simp only [hw, hp, mul_zero, add_zero]
    rw [orderMoment_eq_fintype_sum]
    cases q with
    | zero => simp only [pow_zero, mul_one, le_refl]
    | succ q =>
      simp only [zero_pow (Nat.succ_ne_zero q), mul_zero, Finset.sum_const_zero]
      positivity

/-! ### Degree eight -/

namespace DegreeEight

open BinaryDegreeEightOrderDirect

abbrev Action := BinaryDegreeEightNormalizerSaturatedDirect.Action

def scalar (s n : ℕ) : ℝ :=
  menuScalar (fun _ : Action ↦ 4) BinaryDegreeEightNormalizerSaturatedDirect.action s
    (fun i A ↦ (selection i).toPartial.prefixDegree A)
    (fun i A ↦ (selection i).toPartial.liftConstant A)
    (fun i A ↦ (selection i).toPartial.gapParameter A) n

def row (s n m : ℕ) : ℝ :=
  menuRow (fun _ : Action ↦ 4) BinaryDegreeEightNormalizerSaturatedDirect.action s
    (fun i A ↦ (selection i).toPartial.liftConstant A)
    (fun i A ↦ (selection i).toPartial.gapParameter A) n m

theorem scalar_nonneg (s n : ℕ) : 0 ≤ scalar s n :=
  menuScalar_nonneg _ _ s _ _ _ (fun i A ↦ (selection i).toPartial.liftConstant_nonneg A) n

theorem row_nonneg (s n m : ℕ) : 0 ≤ row s n m :=
  menuRow_nonneg _ _ s _ _ (fun i A ↦ (selection i).toPartial.liftConstant_nonneg A) n m

theorem row_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : row s n m = 0 :=
  menuRow_forward _ _ s _ _ (fun _ ↦ by norm_num) hnm

theorem classRecurrence (s n : ℕ) (hn : 8 ≤ n) :
    familyClassSum s (directFamily n) / classBenchmark s n ≤
      scalar s n + ∑ m ∈ Finset.range n, row s n m * classMomentRatio s m :=
  menu_classRecurrence (fun _ : Action ↦ 4) BinaryDegreeEightNormalizerSaturatedDirect.action s n
    (fun _ ↦ hn) (fun _ ↦ by norm_num) (directFamily n) (fun i ↦ localPredicate i)
    (fun i ↦ localPredicate_natural i) (directFamily_cover hn)
    (fun i A ↦ (selection i).toPartial.prefixDegree A)
    (fun i A ↦ (selection i).toPartial.liftConstant A)
    (fun i A ↦ (selection i).toPartial.gapParameter A)
    (fun i A J ↦ (selection i).toPartial.momentWeight A J)
    (fun i A ↦ (selection i).toPartial.liftConstant_nonneg A)
    (fun i A ↦ ((selection i).toPartial.gapParameter_pos A).le)
    (fun i A J ↦ (selection i).toPartial.original_envelope A J)
    (fun i A q ↦ selection_orderMoment_le (selection i) A s (n - 2 * 4) q)

theorem row_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, row s n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuRow_decay _ _ s _ _ (fun _ ↦ by norm_num)
    (fun i A ↦ (selection i).toPartial.liftConstant_nonneg A)
    (fun i A ↦ (selection i).toPartial.gapParameter_pos A)

theorem scalar_decay (s : ℕ) (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, scalar s n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuScalar_decay _ _ s hcoarse _ _ _
    (fun i A ↦ (selection i).toPartial.liftConstant_nonneg A)
    (fun i A ↦ (selection i).toPartial.gapParameter_pos A)

end DegreeEight

/-! ### Degree sixteen -/

namespace Degree16

open BinaryDegree16OrderDirect

abbrev Action := BinaryDegree16NormalizerSaturatedDirect.Action

def scalar (s n : ℕ) : ℝ :=
  menuScalar (fun _ : Action ↦ 8) BinaryDegree16NormalizerSaturatedDirect.action s
    (fun i A ↦ (selection i).toPartial.prefixDegree A)
    (fun i A ↦ (selection i).toPartial.liftConstant A)
    (fun i A ↦ (selection i).toPartial.gapParameter A) n

def row (s n m : ℕ) : ℝ :=
  menuRow (fun _ : Action ↦ 8) BinaryDegree16NormalizerSaturatedDirect.action s
    (fun i A ↦ (selection i).toPartial.liftConstant A)
    (fun i A ↦ (selection i).toPartial.gapParameter A) n m

theorem scalar_nonneg (s n : ℕ) : 0 ≤ scalar s n :=
  menuScalar_nonneg _ _ s _ _ _ (fun i A ↦ (selection i).toPartial.liftConstant_nonneg A) n

theorem row_nonneg (s n m : ℕ) : 0 ≤ row s n m :=
  menuRow_nonneg _ _ s _ _ (fun i A ↦ (selection i).toPartial.liftConstant_nonneg A) n m

theorem row_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : row s n m = 0 :=
  menuRow_forward _ _ s _ _ (fun _ ↦ by norm_num) hnm

theorem classRecurrence (s n : ℕ) (hn : 16 ≤ n) :
    familyClassSum s (directFamily n) / classBenchmark s n ≤
      scalar s n + ∑ m ∈ Finset.range n, row s n m * classMomentRatio s m :=
  menu_classRecurrence (fun _ : Action ↦ 8) BinaryDegree16NormalizerSaturatedDirect.action s n
    (fun _ ↦ hn) (fun _ ↦ by norm_num) (directFamily n) (fun i ↦ localPredicate i)
    (fun i ↦ localPredicate_natural i) (directFamily_cover hn)
    (fun i A ↦ (selection i).toPartial.prefixDegree A)
    (fun i A ↦ (selection i).toPartial.liftConstant A)
    (fun i A ↦ (selection i).toPartial.gapParameter A)
    (fun i A J ↦ (selection i).toPartial.momentWeight A J)
    (fun i A ↦ (selection i).toPartial.liftConstant_nonneg A)
    (fun i A ↦ ((selection i).toPartial.gapParameter_pos A).le)
    (fun i A J ↦ (selection i).toPartial.original_envelope A J)
    (fun i A q ↦ selection_orderMoment_le (selection i) A s (n - 2 * 8) q)

theorem row_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, row s n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuRow_decay _ _ s _ _ (fun _ ↦ by norm_num)
    (fun i A ↦ (selection i).toPartial.liftConstant_nonneg A)
    (fun i A ↦ (selection i).toPartial.gapParameter_pos A)

theorem scalar_decay (s : ℕ) (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, scalar s n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuScalar_decay _ _ s hcoarse _ _ _
    (fun i A ↦ (selection i).toPartial.liftConstant_nonneg A)
    (fun i A ↦ (selection i).toPartial.gapParameter_pos A)

end Degree16

/-! ### The finite prefix degrees `1024` and `2048` -/

namespace FinitePrefix

open SymmetricSubgroupAsymptotics.BinaryOriginalFinitePrefixPhysical

theorem orderMoment_pow_le (i : Action) (N : {N : Subgroup (action i) // N.Normal})
    (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * momentWeight i N J ^ q) ≤
      orderMoment s (b + q * prefixDegree i N) := by
  simpa only [momentWeight, prefixDegree, Nat.card_fin] using
    OrderMoments.BinaryPairFrame.zeroCutMomentWeight_orderMoment_le (pairing i).chosenFrame N.1
      s b q

def scalar (s n : ℕ) : ℝ :=
  menuScalar BinaryOriginalFinitePrefixPhysical.halfDegree action s prefixDegree liftConstant gapParameter n

def row (s n m : ℕ) : ℝ := menuRow BinaryOriginalFinitePrefixPhysical.halfDegree action s liftConstant gapParameter n m

theorem halfDegree_pos (i : Action) : 0 < BinaryOriginalFinitePrefixPhysical.halfDegree i := halfWidth_pos i.1

theorem scalar_nonneg (s n : ℕ) : 0 ≤ scalar s n :=
  menuScalar_nonneg _ _ s _ _ _ liftConstant_nonneg n

theorem row_nonneg (s n m : ℕ) : 0 ≤ row s n m :=
  menuRow_nonneg _ _ s _ _ liftConstant_nonneg n m

theorem row_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : row s n m = 0 :=
  menuRow_forward _ _ s _ _ halfDegree_pos hnm

theorem classRecurrence (s n : ℕ) (hn : 2048 ≤ n) :
    familyClassSum s (physicalFamily n) / classBenchmark s n ≤
      scalar s n + ∑ m ∈ Finset.range n, row s n m * classMomentRatio s m :=
  menu_classRecurrence BinaryOriginalFinitePrefixPhysical.halfDegree action s n (fun i ↦ (width_le i.1).trans hn) halfDegree_pos
    (physicalFamily n) (fun _ _ ↦ True) (fun _ _ _ _ ↦ trivial) (cover hn)
    prefixDegree liftConstant gapParameter (fun i N J ↦ momentWeight i N J)
    liftConstant_nonneg (fun i N ↦ (gapParameter_pos i N).le)
    (fun i N J ↦ original_envelope i N (fun _ ↦ True) J)
    (fun i N q ↦ orderMoment_pow_le i N s (n - 2 * BinaryOriginalFinitePrefixPhysical.halfDegree i) q)

theorem row_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, row s n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuRow_decay _ _ s _ _ halfDegree_pos liftConstant_nonneg gapParameter_pos

theorem scalar_decay (s : ℕ) (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, scalar s n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuScalar_decay _ _ s hcoarse _ _ _ liftConstant_nonneg gapParameter_pos

end FinitePrefix

/-! ### The small pair degrees `32` through `512` -/

namespace SmallPair

open SymmetricSubgroupAsymptotics.BinaryOriginalSmallPairPhysical

theorem orderMoment_pow_le (i : Action) (N : {N : Subgroup (action i) // N.Normal})
    (s b q : ℕ) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * momentWeight i N J ^ q) ≤
      orderMoment s (b + q * prefixDegree i N) := by
  unfold momentWeight prefixDegree selectedEntry
  split_ifs with hs
  · dsimp only [smallEntry]
    have key : ∀ C : {C : Submodule (ZMod 2) (sectionModule i N) //
        C ≤ (sectionModule i N).ρ.invariants},
        (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s *
          SymmetricSubgroupAsymptotics.OriginalCentralCutFusion.momentWeight
            (sectionModule i N) C J ^ q) ≤
        orderMoment s (b + q * SymmetricSubgroupAsymptotics.OriginalCentralCutFusion.prefixDegree
          (sectionModule i N) C (SymmetricSubgroupAsymptotics.BinaryOriginalSmallPairPhysical.halfDegree i)) := by
      intro C
      exact OrderMoments.OriginalCentralCutFusion.momentWeight_orderMoment_le
        (sectionModule i N) C (pairing i).chosenFrame.top.range.subtype Subtype.val_injective
        ((pairing i).chosenFrame.sectionTopQuotient N.1)
        ((pairing i).chosenFrame.sectionTopQuotient_surjective N.1) s b q
    exact key _
  · dsimp only [largeEntry]
    have key : ∀ C : SymmetricSubgroupAsymptotics.BinaryOrderSevenCharacterCertificate
        (action i) N.1,
        (∑ J : Subgroup (Equiv.Perm (Fin b)), (Nat.card J : ℝ) ^ s * C.momentWeight J ^ q) ≤
        orderMoment s (b + q * C.prefixDegree) := by
      intro C
      exact OrderMoments.BinaryOrderSevenCharacterCertificate.orderMoment_le C s b q
    exact key _

def scalar (s n : ℕ) : ℝ :=
  menuScalar BinaryOriginalSmallPairPhysical.halfDegree action s prefixDegree liftConstant gapParameter n

def row (s n m : ℕ) : ℝ := menuRow BinaryOriginalSmallPairPhysical.halfDegree action s liftConstant gapParameter n m

theorem halfDegree_pos (i : Action) : 0 < BinaryOriginalSmallPairPhysical.halfDegree i := halfWidth_pos i.1

theorem scalar_nonneg (s n : ℕ) : 0 ≤ scalar s n :=
  menuScalar_nonneg _ _ s _ _ _ liftConstant_nonneg n

theorem row_nonneg (s n m : ℕ) : 0 ≤ row s n m :=
  menuRow_nonneg _ _ s _ _ liftConstant_nonneg n m

theorem row_forward (s : ℕ) {n m : ℕ} (hnm : n ≤ m) : row s n m = 0 :=
  menuRow_forward _ _ s _ _ halfDegree_pos hnm

theorem classRecurrence (s n : ℕ) (hn : 512 ≤ n) :
    familyClassSum s (physicalFamily n) / classBenchmark s n ≤
      scalar s n + ∑ m ∈ Finset.range n, row s n m * classMomentRatio s m :=
  menu_classRecurrence BinaryOriginalSmallPairPhysical.halfDegree action s n (fun i ↦ (width_le i.1).trans hn) halfDegree_pos
    (physicalFamily n) (fun _ _ ↦ True) (fun _ _ _ _ ↦ trivial) (cover hn)
    prefixDegree liftConstant gapParameter (fun i N J ↦ momentWeight i N J)
    liftConstant_nonneg (fun i N ↦ (gapParameter_pos i N).le)
    (fun i N J ↦ original_envelope i N (fun _ ↦ True) J)
    (fun i N q ↦ orderMoment_pow_le i N s (n - 2 * BinaryOriginalSmallPairPhysical.halfDegree i) q)

theorem row_decay (s : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range n, row s n m ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuRow_decay _ _ s _ _ halfDegree_pos liftConstant_nonneg gapParameter_pos

theorem scalar_decay (s : ℕ) (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop, scalar s n ≤ C * (2 : ℝ) ^ (-κ * (n : ℝ)) :=
  menuScalar_decay _ _ s hcoarse _ _ _ liftConstant_nonneg gapParameter_pos

end SmallPair

end SymmetricSubgroupAsymptotics.BinaryDirectClassSums

end
