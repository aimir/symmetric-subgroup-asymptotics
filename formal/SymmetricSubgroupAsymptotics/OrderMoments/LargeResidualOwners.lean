import SymmetricSubgroupAsymptotics.OrderMoments.EarlierOrderPackage
import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7F20MarkedC4Numerics

/-!
# Weighted owners of the large residual sector

The large residual sector has four kinds of owners: ordinary owners, which carry a weighted
package (`PreE7EarlierOrderPackage`), and the `B6`, `Y1`, and `SNS2` owners, whose rows are
summed over their sources (`TailOnlyOrderRows`). This file defines the weighted family action
of the sector and shows that every owner source of the classification satisfies it
(`PreE7RankTailOwnerSourceData.orderOwner`).

Two kinds of ordinary sources need a weighted package. The template sources of the count bound
each complete source separately (`PreE7OrdinaryNumericalSourceData.toOrderPackage`). The `F20`
source sums its hot sources, which are charged with `(b!)^s`. Its hot scalar has quadratic decay,
so the factorial power does not change the decay
(`exponentialScalarBound_of_factorialPow_quadratic`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu

/-- A scalar at most a constant times `(b!)^s` times a scalar with eventual quadratic decay
decays exponentially. -/
def exponentialScalarBound_of_factorialPow_quadratic (s : ℕ) {Y X : ℕ → ℝ} {C0 K c : ℝ}
    (hC0 : 0 ≤ C0) (hK : 0 ≤ K) (hc : 0 < c)
    (hYX : ∀ b, Y b ≤ C0 * (b.factorial : ℝ) ^ s * X b)
    (hX : ∀ᶠ b : ℕ in atTop, X b ≤ K * (2 : ℝ) ^ (-c * (b : ℝ) ^ 2)) :
    ExponentialScalarBound Y := by
  let γ : ℝ := c / (2 * ((s : ℝ) + 1))
  have hγ : 0 < γ := by positivity
  have hsγ : ((s : ℝ) + 1) * γ = c / 2 := by
    dsimp only [γ]
    field_simp
  have hsγ' : (s : ℝ) * γ ≤ c / 2 := by nlinarith
  let H := eventually_atTop.mp (hX.and (eventually_succ_le_two_rpow hγ))
  let N := Classical.choose H
  have hN := Classical.choose_spec H
  refine
    { threshold := max N 1
      rate := c / 2
      constant := C0 * K + 1
      rate_pos := by positivity
      constant_pos := by positivity
      bound := ?_ }
  intro b hb
  have hbN : N ≤ b := (le_max_left _ _).trans hb
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  obtain ⟨hXb, hsucc⟩ := hN b hbN
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hfac : ((b.factorial : ℕ) : ℝ) ^ s ≤ (2 : ℝ) ^ ((s : ℝ) * γ * (b : ℝ) ^ 2) := by
    have hfacR : ((b.factorial : ℕ) : ℝ) ≤ (((b + 1 : ℕ) : ℝ) ^ b) := by
      exact_mod_cast Nat.factorial_le_pow b |>.trans (Nat.pow_le_pow_left (Nat.le_succ b) b)
    calc
      ((b.factorial : ℕ) : ℝ) ^ s ≤ ((((b + 1 : ℕ) : ℝ) ^ b) ^ s) :=
        pow_le_pow_left₀ (by positivity) hfacR s
      _ = (((b + 1 : ℕ) : ℝ) ^ (s * b)) := by ring
      _ ≤ (((2 : ℝ) ^ (γ * b)) ^ (s * b)) :=
        pow_le_pow_left₀ (by positivity) hsucc _
      _ = (2 : ℝ) ^ ((s : ℝ) * γ * (b : ℝ) ^ 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
  have hexp : (s : ℝ) * γ * (b : ℝ) ^ 2 + -c * (b : ℝ) ^ 2 ≤ -(c / 2) * (b : ℝ) := by
    have hb2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    have h1 : (s : ℝ) * γ * (b : ℝ) ^ 2 ≤ c / 2 * (b : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hsγ' (by positivity)
    have h2 : c / 2 * (b : ℝ) ≤ c / 2 * (b : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    linarith
  have hfac0 : (0 : ℝ) ≤ C0 * (b.factorial : ℝ) ^ s := by positivity
  calc
    Y b ≤ C0 * (b.factorial : ℝ) ^ s * X b := hYX b
    _ ≤ C0 * (b.factorial : ℝ) ^ s * (K * (2 : ℝ) ^ (-c * (b : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hXb hfac0
    _ ≤ C0 * (2 : ℝ) ^ ((s : ℝ) * γ * (b : ℝ) ^ 2) * (K * (2 : ℝ) ^ (-c * (b : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC0) (by positivity)
    _ = C0 * K * (2 : ℝ) ^ ((s : ℝ) * γ * (b : ℝ) ^ 2 + -c * (b : ℝ) ^ 2) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ C0 * K * (2 : ℝ) ^ (-(c / 2) * (b : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
        (mul_nonneg hC0 hK)
    _ ≤ (C0 * K + 1) * (2 : ℝ) ^ (-(c / 2) * (b : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end SymmetricSubgroupAsymptotics.OrderMoments

namespace SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu

open OrderMoments

/-! ### `F20` -/

namespace PreE7F20Source

variable {w : ℕ} {i : PreE7NonPairActionClass w} (S : PreE7F20Source w i)

include S

/-- The hot fibres of an `F20` source. -/
def hotFibre (b : ℕ) : ℝ :=
  ∑ J ∈ Finset.univ.filter (fun J : Subgroup (Equiv.Perm (Fin b)) => F20Hot J),
    preE7F20Fibre i J

omit S in
theorem hotFibre_nonneg (b : ℕ) : 0 ≤ hotFibre (i := i) b :=
  Finset.sum_nonneg fun J _ => by unfold preE7F20Fibre; positivity

/-- The source-summed bound of an `F20` owner, for every source weight. -/
theorem weightedSummed (hM4 : GlobalMarkedC4MomentBound) (b : ℕ)
    (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop) (W : SourceWeight b) :
    (∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w i) P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        (((S.numericalPackage hM4).package.certificate.D b *
            (2 : ℝ) ^ ((S.numericalPackage hM4).package.certificate.eta * b)) *
            completeQuotientWeight (R := PUnit.{1}) J +
          (S.numericalPackage hM4).package.certificate.T b *
            (2 : ℝ) ^ ((S.numericalPackage hM4).package.certificate.theta * b))) +
        W.bound * hotFibre (i := i) b := by
  have hD : (S.numericalPackage hM4).package.certificate.D b = 0 := rfl
  have hT : (S.numericalPackage hM4).package.certificate.T b = preE7F20ColdConstant := rfl
  have hθ : (S.numericalPackage hM4).package.certificate.theta = preE7F20Eta := rfl
  simp only [hD, hT, hθ, zero_mul, zero_add]
  have hc := preE7F20ColdConstant_pos
  exact W.sum_mul_le_of_hot_cold _ _ F20Hot _
    (fun J => fusionCompleteSourceSum_nonneg _ P J) (fun _ => by positivity)
    (fun J hJ => (S.completeSource_le P J).trans (S.fibre_cold J hJ))
    (Finset.sum_le_sum fun J _ => S.completeSource_le P J)

/-- The hot scalar of an `F20` owner, charged with any factorial power, decays. -/
def rawExceptional_decay (hM4 : GlobalMarkedC4MomentBound) (t : ℕ) :
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (preE7ActionNormalizer w i) * ((b.factorial : ℝ) ^ t * hotFibre (i := i) b)) := by
  refine exponentialScalarBound_of_factorialPow_quadratic t
    (C0 := 1)
    (K := eulerProduct⁻¹ * preE7F20ColdConstant) (c := 1 / 512) (X := preE7F20ExceptionalScalar i)
    zero_le_one
    (mul_nonneg (inv_nonneg.mpr euler_positive.le) preE7F20ColdConstant_pos.le)
    (by norm_num) ?_ ?_
  · intro b
    apply le_of_eq
    change _ = 1 * (b.factorial : ℝ) ^ t *
      (growingQuotientNormalizedPointing b w (preE7ActionNormalizer w i) * hotFibre (i := i) b)
    ring
  · filter_upwards [S.exceptionalScalar_eventually hM4] with b hb
    refine hb.trans_eq ?_
    rw [show -((b : ℝ) ^ 2) / 512 = -(1 / 512) * (b : ℝ) ^ 2 by ring]

/-- The weighted package of an `F20` owner. -/
def orderPackage (hM4 : GlobalMarkedC4MomentBound) : PreE7EarlierOrderPackage .f20 w i :=
  PreE7EarlierOrderPackage.ofSummedBase (S.numericalPackage hM4) (R := PUnit.{1}) (v := 1) rfl
    (1 : PUnit.{1} →* Equiv.Perm (Fin 1)) (fun a b _ => Subsingleton.elim a b)
    (fun b => hotFibre (i := i) b) (hotFibre_nonneg (i := i))
    (fun b P _ W => S.weightedSummed hM4 b P W)
    (fun _ t => S.rawExceptional_decay hM4 t)
    (by rw [S.width_eq]; norm_num)

end PreE7F20Source

/-! ### Semisimple packages -/

/-- Both branches of the semisimple ordinary package keep its comparator certificate. -/
theorem preE7OrdinarySemisimpleNumericalPackage_certificate
    (hgen : PermutationSubgroupGeneratorBound)
    (family : PreE7NoPairNoC3EarlierOwnerFamily)
    (hfamily : IsPreE7OrdinarySemisimpleFamily family)
    {w : ℕ} {i : PreE7NonPairActionClass w}
    (source : SemisimpleCertificateSourceData family w i) :
    (preE7OrdinarySemisimpleNumericalPackage hgen family hfamily source).package.certificate =
      .ofComparator (ordinarySemisimpleCertificate hgen family hfamily source) := by
  unfold preE7OrdinarySemisimpleNumericalPackage
  split_ifs with hns
  · subst hns
    rfl
  · rfl

end SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu

/-! ### Ordinary sources and owners -/

namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding
  PreE7OrdinaryNumericalSourceData PreE7RankTailOwnerSourceData
  PreE7RankTailSourceOrYonedaTopData PreE7NumericalRankTailResidualChoice
  PreE7CompleteSourceNumericalData
open _root_.SymmetricSubgroupAsymptotics.OrderMoments

/-- The weighted package of an ordinary source. The template sources bound each complete source
separately, so their packages are those of the count. -/
noncomputable def PreE7OrdinaryNumericalSourceData.toOrderPackage
    (lit : PreE7CharacterLiterature) (hgen : PermutationSubgroupGeneratorBound)
    {family : PreE7NoPairNoC3EarlierOwnerFamily} {w : ℕ} {i : PreE7NonPairActionClass w}
    (S : PreE7OrdinaryNumericalSourceData family w i) :
    PreE7EarlierOrderPackage family w i := by
  cases S with
  | refined hfamily source =>
      exact .ofComparatorBase (preE7_refinedCapacityCertificate family hfamily w i source)
        (preE7RefinedCapacityNumericalPackage family hfamily source) rfl
  | comparator hfamily source =>
      exact .ofComparatorBase (preE7_comparatorAbelianTowerCertificate family hfamily w i source)
        (preE7ComparatorAbelianTowerNumericalPackage family hfamily w i source) rfl
  | character hfamily source =>
      exact .ofComparatorBase (preE7_characterCertificate family hfamily w i source.source lit)
        (preE7CharacterNumericalPackage lit family hfamily source) rfl
  | semisimple hfamily source =>
      exact .ofComparatorBase (ordinarySemisimpleCertificate hgen family hfamily source)
        (preE7OrdinarySemisimpleNumericalPackage hgen family hfamily source)
        (preE7OrdinarySemisimpleNumericalPackage_certificate hgen family hfamily source)
  | completeSource source => exact .ofCompleteSourceData source
  | small source => exact .ofComparatorBase (source.data.certificate family) source.toPackage rfl
  | package source => exact source

/-- The weighted family action of the large residual sector: a weighted package, or a source of
one of the three special owners. -/
def preE7LargeResidualOrderFamilyAction (family : PreE7NoPairNoC3EarlierOwnerFamily)
    (w : ℕ) (U : PreE7NonPairActionClass w) : Prop :=
  Nonempty (PreE7EarlierOrderPackage family w U) ∨
    (family = .b6 ∧ Nonempty (PreE7B6SourceData w U)) ∨
    (family = .y1 ∧ Nonempty (PreE7Y1SourceData w U)) ∨
    (family = .sns2 ∧ Nonempty (PreE7Sns2SourceData w U))

/-- Every owner source gives an owner of the weighted family action. -/
theorem PreE7RankTailOwnerSourceData.orderOwner
    (lit : PreE7CharacterLiterature) (hgen : PermutationSubgroupGeneratorBound)
    (hM4 : GlobalMarkedC4MomentBound) {w : ℕ} {U : PreE7NonPairActionClass w}
    (S : PreE7RankTailOwnerSourceData w U) :
    ∃ k : Fin preE7NoPairNoC3EarlierOwnerCount,
      preE7LargeResidualOrderFamilyAction (preE7NoPairNoC3EarlierOwnerEquiv k) w U := by
  cases S with
  | ordinary family source =>
      refine ⟨preE7NoPairNoC3EarlierOwnerEquiv.symm family, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact Or.inl ⟨source.toOrderPackage lit hgen⟩
  | b6 source =>
      refine ⟨preE7NoPairNoC3EarlierOwnerEquiv.symm .b6, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact Or.inr (Or.inl ⟨rfl, ⟨source⟩⟩)
  | y1 source =>
      refine ⟨preE7NoPairNoC3EarlierOwnerEquiv.symm .y1, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨source⟩⟩))
  | sns2 source =>
      refine ⟨preE7NoPairNoC3EarlierOwnerEquiv.symm .sns2, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, ⟨source⟩⟩))
  | f20 source =>
      refine ⟨preE7NoPairNoC3EarlierOwnerEquiv.symm .f20, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact Or.inl ⟨source.orderPackage hM4⟩

end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Non2UnipotentPrefixFiniteMenu

end
