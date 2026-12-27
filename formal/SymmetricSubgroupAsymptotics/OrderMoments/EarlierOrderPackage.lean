module

public import SymmetricSubgroupAsymptotics.OrderMoments.AdditiveExceptionalOrderEngine
public import SymmetricSubgroupAsymptotics.OrderMoments.SummedExceptionalOrderEngine
public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7CompleteSourceComparator

@[expose] public section

/-!
# Earlier-owner packages weighted by order

An earlier-owner package of the pre-`E7` catalogue (`PreE7EarlierNumericalPackage`) keeps only
a bound on the number of subgroups of a cell. The weighted bound needs the per-source envelope
behind it. A weighted package is therefore an old package together with the weighted local
bound for its own coefficients and a weighted exceptional scalar.

All coefficients, transfer parameters and growth facts are those of the old package. Only the
local inequality and the exceptional scalar are new. The comparator and complete-source
constructors prove the weighted bound from the same envelopes as the old ones, with zero
exceptional scalar. A package whose old bound came from a source-summed envelope with an
exceptional term takes the weighted summed envelope and the decay of its exceptional scalar
(`ofSummedBase`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu

variable {family : PreE7NoPairNoC3EarlierOwnerFamily} {w : ℕ} {i : PreE7NonPairActionClass w}

/-- The normalizer order of a retained action. -/
abbrev preE7ActionNormalizer (w : ℕ) (i : PreE7NonPairActionClass w) : ℝ :=
  Nat.card (Subgroup.normalizer (preE7NonPairAction w i : Set (Equiv.Perm (Fin w))))

theorem preE7ActionNormalizer_pos (w : ℕ) (i : PreE7NonPairActionClass w) :
    0 < preE7ActionNormalizer w i := by
  unfold preE7ActionNormalizer
  exact_mod_cast (Nat.card_pos (α := Subgroup.normalizer
    (preE7NonPairAction w i : Set (Equiv.Perm (Fin w)))))

/-- The weighted local bound of an earlier-owner certificate, with an exceptional scalar `X s`
for each weight exponent `s`. -/
def PreE7EarlierOrderBound (C : PreE7EarlierLocalCertificate family w i)
    (X : ℕ → ℕ → ℝ) : Prop :=
  ∀ (s b : ℕ) (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop),
    FusionOrbitNatural (preE7NonPairAction w i) P →
    (∀ H, P H → preE7NoPairNoC3BroadActionPredicate w i b H) →
    (∑ᶠ K : FusionOrbitFamily (preE7NonPairAction w i)
        (FusionAcceptedOrbitPredicate (preE7NonPairAction w i) P), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card (preE7NonPairAction w i) : ℝ) ^ s *
        (growingQuotientHotKernel (orderMoment s) b w C.v (C.D b)
            (preE7ActionNormalizer w i) C.eta C.delta C.cutoff +
          weightedWidthColdKernel s b w (C.D b) (preE7ActionNormalizer w i) C.alpha *
            orderMomentRatio s b +
          weightedWidthColdKernel s b w (C.T b) (preE7ActionNormalizer w i) C.theta *
            orderMomentRatio s b) +
        X s b

/-- The source-summed envelope of an earlier-owner certificate, for every source weight: the
complete sources weighted by `W` are at most the weighted comparator and tail rows plus the raw
exceptional term `E b` charged with the bound of `W`. -/
def PreE7EarlierSourceEnvelope (C : PreE7EarlierLocalCertificate family w i)
    (R : Type) [Group R] [Finite R] (E : ℕ → ℝ) : Prop :=
  ∀ (b : ℕ) (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop),
    (∀ H, P H → preE7NoPairNoC3BroadActionPredicate w i b H) → ∀ W : SourceWeight b,
    ∑ J : Subgroup (Equiv.Perm (Fin b)),
        W.weight J * fusionCompleteSourceSum (preE7NonPairAction w i) P J ≤
      ∑ J : Subgroup (Equiv.Perm (Fin b)), W.weight J *
        ((C.D b * (2 : ℝ) ^ (C.eta * b)) * completeQuotientWeight (R := R) J +
          C.T b * (2 : ℝ) ^ (C.theta * b)) + W.bound * E b

/-- An earlier-owner package with its weighted local bound. It also keeps the source-summed
envelope behind the bound, with its raw exceptional term `raw` and the decay of `raw` charged with
every factorial power, from which the class bounds are proved. -/
structure PreE7EarlierOrderPackage (family : PreE7NoPairNoC3EarlierOwnerFamily)
    (w : ℕ) (i : PreE7NonPairActionClass w) where
  base : PreE7EarlierNumericalPackage family w i
  X : ℕ → ℕ → ℝ
  order_bound : PreE7EarlierOrderBound base.package.certificate X
  exceptional : ∀ s, FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)) →
    ExponentialScalarBound (X s)
  exceptional_support : (∀ s, X s = 0) ∨ w ≤ 12288
  R : Type
  [groupR : Group R]
  [finiteR : Finite R]
  action : R →* Equiv.Perm (Fin base.package.certificate.v)
  action_injective : Function.Injective action
  raw : ℕ → ℝ
  raw_nonneg : ∀ b, 0 ≤ raw b
  envelope : PreE7EarlierSourceEnvelope base.package.certificate R raw
  rawExceptional : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)) → ∀ t : ℕ,
    ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
      (preE7ActionNormalizer w i) * ((b.factorial : ℝ) ^ t * raw b))
  raw_support : (∀ b, raw b = 0) ∨ w ≤ 12288

attribute [instance] PreE7EarlierOrderPackage.groupR PreE7EarlierOrderPackage.finiteR

/-- A pointwise envelope gives the source-summed envelope with zero raw exceptional term. -/
theorem preE7EarlierSourceEnvelope_of_le (C : PreE7EarlierLocalCertificate family w i)
    (R : Type) [Group R] [Finite R]
    (henvelope : ∀ (b : ℕ) (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop),
      (∀ H, P H → preE7NoPairNoC3BroadActionPredicate w i b H) →
      ∀ J : Subgroup (Equiv.Perm (Fin b)),
        fusionCompleteSourceSum (preE7NonPairAction w i) P J ≤
          (C.D b * (2 : ℝ) ^ (C.eta * b)) * completeQuotientWeight (R := R) J +
            C.T b * (2 : ℝ) ^ (C.theta * b)) :
    PreE7EarlierSourceEnvelope C R (fun _ => 0) := by
  intro b P hPbroad W
  rw [mul_zero, add_zero]
  exact W.sum_mul_le_of_le _ _ (henvelope b P hPbroad)

/-- An injective action of degree `v` as an action of an equal degree. -/
def castAction {R : Type} [Group R] {v v' : ℕ} (hv : v = v') (ρ : R →* Equiv.Perm (Fin v)) :
    R →* Equiv.Perm (Fin v') :=
  (finCongr hv).permCongrHom.toMonoidHom.comp ρ

theorem castAction_injective {R : Type} [Group R] {v v' : ℕ} (hv : v = v')
    {ρ : R →* Equiv.Perm (Fin v)} (hρ : Function.Injective ρ) :
    Function.Injective (castAction hv ρ) :=
  (finCongr hv).permCongrHom.injective.comp hρ

/-- The zero exceptional scalar decays. -/
def zeroExponentialScalarBound : ExponentialScalarBound (fun _ => (0 : ℝ)) where
  threshold := 0
  rate := 1
  constant := 1
  rate_pos := by norm_num
  constant_pos := by norm_num
  bound := fun _ _ => by positivity

/-- A complete-source envelope with comparator and additive tail gives the weighted local
bound with zero exceptional scalar. -/
theorem preE7EarlierOrderBound_of_envelope (C : PreE7EarlierLocalCertificate family w i)
    {R : Type*} [Group R] [Finite R] (ρR : R →* Equiv.Perm (Fin C.v))
    (hρR : Function.Injective ρR)
    (henvelope : ∀ (b : ℕ) (P : Subgroup (preE7NonPairAction w i × Equiv.Perm (Fin b)) → Prop),
      (∀ H, P H → preE7NoPairNoC3BroadActionPredicate w i b H) →
      ∀ J : Subgroup (Equiv.Perm (Fin b)),
        fusionCompleteSourceSum (preE7NonPairAction w i) P J ≤
          (C.D b * (2 : ℝ) ^ (C.eta * b)) * completeQuotientWeight (R := R) J +
            C.T b * (2 : ℝ) ^ (C.theta * b)) :
    PreE7EarlierOrderBound C (fun _ _ => 0) := by
  intro s b P hP hPbroad
  have h := fusionPhysical_growingQuotient_additiveTail_orderKernel_bound
    (preE7NonPairAction w i) P hP s ρR hρR (C.D b) (C.T b) C.eta C.theta C.delta C.cutoff
    (C.D_nonneg b) (C.T_nonneg b) (henvelope b P hPbroad)
  rw [← C.alpha_eq] at h
  rw [add_zero]
  exact h

namespace PreE7EarlierOrderPackage

/-- The weighted form of `PreE7EarlierNumericalPackage.ofComparator` and its variants: any old
package whose certificate is `ofComparator C`. -/
def ofComparatorBase (C : PreE7EarlierActionComparatorCertificate family w i)
    (base : PreE7EarlierNumericalPackage family w i)
    (hbase : base.package.certificate = .ofComparator C) :
    PreE7EarlierOrderPackage family w i where
  base := base
  X := fun _ _ => 0
  order_bound := by
    rw [hbase]
    refine preE7EarlierOrderBound_of_envelope _ C.action C.action_injective ?_
    intro b P hPbroad J
    change _ ≤ (fusionAxisEnvelopeTotal (preE7NonPairAction w i) (C.C b) *
        (2 : ℝ) ^ (C.eta * b)) * completeQuotientWeight (R := C.R) J +
      fusionAxisEnvelopeTotal (preE7NonPairAction w i) (C.tailCoefficient b) *
        (2 : ℝ) ^ (C.theta * b)
    unfold fusionCompleteSourceSum fusionAxisEnvelopeTotal
    calc
      _ ≤ ∑ N,
          ((C.C b N * (2 : ℝ) ^ (C.eta * b)) *
              completeQuotientWeight (R := C.R) J +
            C.tailCoefficient b N * (2 : ℝ) ^ (C.theta * b)) :=
        Finset.sum_le_sum (fun N _ =>
          (fusionSurvivingEpiCount_mono hPbroad N J).trans
            (C.broad_axis_envelope b N J))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul]
  exceptional := fun _ _ => zeroExponentialScalarBound
  exceptional_support := Or.inl (fun _ => rfl)
  R := C.R
  action := castAction (by rw [hbase]; rfl) C.action
  action_injective := castAction_injective _ C.action_injective
  raw := fun _ => 0
  raw_nonneg := fun _ => le_rfl
  envelope := by
    refine preE7EarlierSourceEnvelope_of_le _ C.R ?_
    intro b P hPbroad J
    rw [hbase]
    change _ ≤ (fusionAxisEnvelopeTotal (preE7NonPairAction w i) (C.C b) *
        (2 : ℝ) ^ (C.eta * b)) * completeQuotientWeight (R := C.R) J +
      fusionAxisEnvelopeTotal (preE7NonPairAction w i) (C.tailCoefficient b) *
        (2 : ℝ) ^ (C.theta * b)
    unfold fusionCompleteSourceSum fusionAxisEnvelopeTotal
    calc
      _ ≤ ∑ N,
          ((C.C b N * (2 : ℝ) ^ (C.eta * b)) *
              completeQuotientWeight (R := C.R) J +
            C.tailCoefficient b N * (2 : ℝ) ^ (C.theta * b)) :=
        Finset.sum_le_sum (fun N _ =>
          (fusionSurvivingEpiCount_mono hPbroad N J).trans
            (C.broad_axis_envelope b N J))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul]
  rawExceptional := fun _ _ =>
    ExponentialScalarBound.ofLe zeroExponentialScalarBound 1 one_pos (fun _ _ => by simp)
  raw_support := Or.inl (fun _ => rfl)

/-- The weighted form of `PreE7CompleteSourceNumericalData.toPackage`, for any old package
whose certificate is the local certificate of a complete-source comparator. -/
def ofCompleteSourceBase (C : PreE7CompleteSourceComparatorCertificate family w i)
    (base : PreE7EarlierNumericalPackage family w i)
    (hbase : base.package.certificate = C.localCertificate) :
    PreE7EarlierOrderPackage family w i where
  base := base
  X := fun _ _ => 0
  order_bound := by
    rw [hbase]
    refine preE7EarlierOrderBound_of_envelope _ C.action C.action_injective ?_
    intro b P hPbroad J
    calc
      fusionCompleteSourceSum (preE7NonPairAction w i) P J ≤
          fusionCompleteSourceSum (preE7NonPairAction w i)
            (preE7NoPairNoC3BroadActionPredicate w i b) J := by
        unfold fusionCompleteSourceSum
        exact Finset.sum_le_sum (fun N _ =>
          fusionSurvivingEpiCount_mono hPbroad N J)
      _ ≤ _ := C.broad_source_envelope b J
  exceptional := fun _ _ => zeroExponentialScalarBound
  exceptional_support := Or.inl (fun _ => rfl)
  R := C.R
  action := castAction (by rw [hbase]; rfl) C.action
  action_injective := castAction_injective _ C.action_injective
  raw := fun _ => 0
  raw_nonneg := fun _ => le_rfl
  envelope := by
    refine preE7EarlierSourceEnvelope_of_le _ C.R ?_
    intro b P hPbroad J
    rw [hbase]
    calc
      fusionCompleteSourceSum (preE7NonPairAction w i) P J ≤
          fusionCompleteSourceSum (preE7NonPairAction w i)
            (preE7NoPairNoC3BroadActionPredicate w i b) J := by
        unfold fusionCompleteSourceSum
        exact Finset.sum_le_sum (fun N _ =>
          fusionSurvivingEpiCount_mono hPbroad N J)
      _ ≤ _ := C.broad_source_envelope b J
  rawExceptional := fun _ _ =>
    ExponentialScalarBound.ofLe zeroExponentialScalarBound 1 one_pos (fun _ _ => by simp)
  raw_support := Or.inl (fun _ => rfl)

/-- The weighted package of complete-source numerical data. -/
def ofCompleteSourceData (D : PreE7CompleteSourceNumericalData family w i) :
    PreE7EarlierOrderPackage family w i :=
  ofCompleteSourceBase D.certificate D.toPackage rfl

/-- The weighted form of a package whose local bound comes from a source-summed envelope with
a raw exceptional term `E b`, for instance the hot sources counted together. In the weighted sum
the term is charged with `(b!)^s`. -/
def ofSummedBase (base : PreE7EarlierNumericalPackage family w i)
    {R : Type} [Group R] [Finite R] {v : ℕ} (hv : v = base.package.certificate.v)
    (ρR : R →* Equiv.Perm (Fin v)) (hρR : Function.Injective ρR)
    (E : ℕ → ℝ) (hE : ∀ b, 0 ≤ E b)
    (hsum : PreE7EarlierSourceEnvelope base.package.certificate R E)
    (hdecay : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ)) → ∀ t : ℕ,
      ExponentialScalarBound (fun b => growingQuotientNormalizedPointing b w
        (preE7ActionNormalizer w i) * ((b.factorial : ℝ) ^ t * E b)))
    (hwidth : w ≤ 12288) :
    PreE7EarlierOrderPackage family w i where
  base := base
  X := fun s b => (Nat.card (preE7NonPairAction w i) : ℝ) ^ s *
    weightedQuotientNormalizedPointing s b w (preE7ActionNormalizer w i) *
      ((b.factorial : ℝ) ^ s * E b)
  order_bound := by
    intro s b P hP hPbroad
    subst hv
    have h := fusionPhysical_growingQuotient_additiveTail_summedExceptional_orderKernel_bound
      (preE7NonPairAction w i) P hP s ρR hρR (base.package.certificate.D b)
      (base.package.certificate.T b) base.package.certificate.eta
      base.package.certificate.theta base.package.certificate.delta
      base.package.certificate.cutoff ((b.factorial : ℝ) ^ s * E b)
      (base.package.certificate.D_nonneg b) (hsum b P hPbroad (orderSourceWeight s b))
    rw [← base.package.certificate.alpha_eq] at h
    exact h
  exceptional := fun s hc =>
    ExponentialScalarBound.orderOfRaw (preE7NonPairAction w i) E hE (hdecay hc) s
  exceptional_support := Or.inr hwidth
  R := R
  action := castAction hv ρR
  action_injective := castAction_injective hv hρR
  raw := E
  raw_nonneg := hE
  envelope := hsum
  rawExceptional := hdecay
  raw_support := Or.inr hwidth

end PreE7EarlierOrderPackage

end SymmetricSubgroupAsymptotics.OrderMoments

end
