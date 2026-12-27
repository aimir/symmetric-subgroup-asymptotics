module

public import SymmetricSubgroupAsymptotics.OrderMoments.S16.S16DirectPhysicalTarget
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierOriginalLabelEmbedding

@[expose] public section

/-!
# Orders of S16 residual subgroups and their physical targets

A positive S16 residual subgroup `H` of old support `C` is encoded by a physical target `K` in a
retained bin. This file proves `|H| ≤ (16!)^C |K|`.

Carrier transport along surjections `α_i : U_i → Q_i` and `β_i : P_i → Q_i` changes the order of
a subgroup of `∏ U_i` by at most the factor `∏ |U_i| / ∏ |P_i|`. The routed source has the order
of `H`, and the target is the transport mapped by a faithful embedding. On a critical orbit the
route is an identity slot, where source and carrier have equal orders. On a positive orbit the
source is the orbit action, of order at most `16!`, and the old support of the orbit is positive.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical BigOperators

namespace SymmetricSubgroupAsymptotics.OrderMoments.S16OrderComparison

open SymmetricSubgroupAsymptotics
open BinaryCarrierWordClosure
open BinaryCarrierProfileTransport
open BinaryCarrierMenuSlots
open BinaryCarrierCanonicalOrbitPhysicalEncoding
open BinaryDegreeEightPhysicalAnalyticClosure

/-! ## Orders under maps, preimages and carrier transport -/

theorem card_le_card_map_mul_card_ker {G G' : Type*} [Group G] [Group G'] [Finite G]
    (f : G →* G') (K : Subgroup G) :
    Nat.card K ≤ Nat.card (K.map f) * Nat.card f.ker := by
  let g := f.comp K.subtype
  have h1 := Subgroup.card_ker_mul_card_range g
  have hr : g.range = K.map f := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hk : Nat.card g.ker ≤ Nat.card f.ker := by
    apply Nat.card_le_card_of_injective
      (fun x : g.ker => (⟨(x.1 : G), x.2⟩ : f.ker))
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    have h' := congrArg (fun z : f.ker => (z : G)) h
    exact h'
  calc
    Nat.card K = Nat.card g.ker * Nat.card g.range := h1.symm
    _ ≤ Nat.card f.ker * Nat.card (K.map f) := by
      rw [hr]
      exact Nat.mul_le_mul_right _ hk
    _ = _ := mul_comm _ _

theorem card_comap_of_surjective {G G' : Type*} [Group G] [Group G'] [Finite G]
    (f : G →* G') (hf : Function.Surjective f) (L : Subgroup G') :
    Nat.card (L.comap f) = Nat.card L * Nat.card f.ker := by
  let g := f.comp (L.comap f).subtype
  have h1 := Subgroup.card_ker_mul_card_range g
  have hr : g.range = L := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype,
      Subgroup.map_comap_eq_self_of_surjective hf]
  have hk : Nat.card g.ker = Nat.card f.ker := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨(x.1 : G), x.2⟩
        invFun := fun y => ⟨⟨y.1, by
          change f y.1 ∈ L
          rw [show f y.1 = 1 from y.2]
          exact L.one_mem⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← h1, hr, hk, mul_comm]

theorem card_comap_of_injective_of_le_range {G G' : Type*} [Group G] [Group G']
    {f : G →* G'} (hf : Function.Injective f) {K : Subgroup G'} (hK : K ≤ f.range) :
    Nat.card (K.comap f) = Nat.card K := by
  rw [← Subgroup.card_map_of_injective hf, Subgroup.map_comap_eq_self hK]

theorem card_relabelSubgroup {X Y : Type*} (e : X ≃ Y) (K : Subgroup (Equiv.Perm X)) :
    Nat.card (relabelSubgroup e K) = Nat.card K := by
  change Nat.card (K.map e.permCongrHom.toMonoidHom) = _
  exact Subgroup.card_map_of_injective e.permCongrHom.injective

section Transport

variable {ι : Type*} [Fintype ι] {U P Q : ι → Type*}
  [∀ i, Group (U i)] [∀ i, Group (P i)] [∀ i, Group (Q i)]
  [∀ i, Finite (U i)] [∀ i, Finite (P i)]

/-- Carrier transport changes the order of a source subgroup by at most the ratio of the
product orders. -/
theorem card_mul_card_le_carrierTransport (α : ∀ i, U i →* Q i) (β : ∀ i, P i →* Q i)
    (hα : ∀ i, Function.Surjective (α i)) (hβ : ∀ i, Function.Surjective (β i))
    (K : Subgroup (∀ i, U i)) :
    Nat.card K * Nat.card (∀ i, P i) ≤
      Nat.card (carrierTransport α β K) * Nat.card (∀ i, U i) := by
  have : ∀ i, Finite (Q i) := fun i => Finite.of_surjective (α i) (hα i)
  let A := carrierProductMap α
  let B := carrierProductMap β
  have hA : Function.Surjective A := carrierProductMap_surjective α hα
  have hB : Function.Surjective B := carrierProductMap_surjective β hβ
  have hAk := Subgroup.card_ker_mul_card_of_surjective (f := A) hA
  have hBk := Subgroup.card_ker_mul_card_of_surjective (f := B) hB
  have hK := card_le_card_map_mul_card_ker A K
  have hT : Nat.card (carrierTransport α β K) =
      Nat.card (K.map A) * Nat.card B.ker :=
    card_comap_of_surjective B hB (K.map A)
  calc
    Nat.card K * Nat.card (∀ i, P i) =
        Nat.card K * Nat.card B.ker * Nat.card (∀ i, Q i) := by
      rw [← hBk]
      ring
    _ ≤ Nat.card (K.map A) * Nat.card A.ker * Nat.card B.ker * Nat.card (∀ i, Q i) := by
      gcongr
    _ = Nat.card (carrierTransport α β K) *
        (Nat.card A.ker * Nat.card (∀ i, Q i)) := by
      rw [hT]
      ring
    _ = _ := by rw [hAk]

end Transport

/-! ## The routed source has the order of the original subgroup -/

theorem card_sourceAt {ι X : Type} [Fintype ι] [DecidableEq ι] [Finite X]
    (Ω : ι → Type) [∀ i, Fintype (Ω i)]
    (U : ∀ i, Subgroup (Equiv.Perm (Ω i)))
    (H : Subgroup (Equiv.Perm X))
    (C : OrbitProfileFromOrbits.Data H U)
    (R : ∀ o : (Σ i, Fin (C.multiplicity i)),
      AxisSlot (U o.1) (CanonicalOrbitWord.axis Ω U H C o)) :
    Nat.card (CanonicalOrbitWord.sourceAt Ω U H C R).1 = Nat.card H := by
  unfold CanonicalOrbitWord.sourceAt BinaryCarrierRoutedWordClosure.routedSource
  dsimp only
  rw [Subgroup.card_map_of_injective (MulEquiv.injective _)]
  unfold CanonicalOrbitWord.exactAxisFamily CanonicalOrbitWord.flatSource
  dsimp only
  rw [Subgroup.card_map_of_injective (MulEquiv.injective _)]
  unfold CanonicalOrbitWord.profileSource
  rw [card_comap_of_injective_of_le_range
    (orbitProfileProductAction_injective _ _)
    (orbitProfileFull_le_product_range (CanonicalOrbitWord.model_full Ω U H C))]
  unfold CanonicalOrbitWord.model
  exact card_relabelSubgroup _ _

/-! ## One routed slot -/

theorem identitySlot_card (g : MixtureKind) {Q : Type} [Group Q]
    (α : mixtureAction g →* Q) (hα : Function.Surjective α) :
    Nat.card (identitySlot g α hα).Source = Nat.card (identitySlot g α hα).carrier := by
  change Nat.card (mixtureAction g) = Nat.card (identityCarrier g)
  rw [identityCarrier, Subgroup.card_top, Nat.card_pi]
  simp

theorem criticalCertifiedSlot_card (i : CriticalActionKind)
    (M : Subgroup (criticalActionSubgroup i)) (hM : M.Normal) :
    Nat.card (BinaryS16JointAxisRouting.criticalCertifiedSlot i M hM).axisSlot.slot.Source =
      Nat.card (BinaryS16JointAxisRouting.criticalCertifiedSlot i M hM).axisSlot.slot.carrier :=
  identitySlot_card _ _ _

section Routes

variable {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
  (hH : S16CanonicalCarrierProfile.ResidualSector H)

theorem points_card_le (o : OrbitProfileFromOrbits.Orbit H) :
    Nat.card (S16JointOrbitData.Points H hH o) ≤ 16 := by
  rw [Nat.card_congr (S16JointOrbitData.localModel H hH o).chart.pointEquiv]
  exact hH.orbit_le o

theorem action_card_le (o : OrbitProfileFromOrbits.Orbit H) :
    Nat.card (S16JointOrbitData.action H hH o) ≤ Nat.factorial 16 :=
  calc
    _ ≤ Nat.card (Equiv.Perm (S16JointOrbitData.Points H hH o)) :=
      Subgroup.card_le_card_group _
    _ = (Nat.card (S16JointOrbitData.Points H hH o)).factorial := Nat.card_perm
    _ ≤ _ := Nat.factorial_le (points_card_le H hH o)

/-- The source of a routed slot is at most `(16!)^c` times its carrier, where `c` is the old
support of the orbit certificate. -/
theorem routeCertificate_card_le
    (q : Σ o, Fin ((S16JointOrbitData.data H hH).multiplicity o))
    (C : BinaryS16DirectCertifiedOrbitProfile.OrbitCertificate H q.1)
    (hp : S16DirectCertifiedOrbitProfile.profile H hH q.1 = C) :
    Nat.card (S16JointAxisRouting.routeCertificate H hH q C hp).axisSlot.slot.Source ≤
      Nat.factorial 16 ^ BinaryS16JointOrbitData.certificateOldSupport H C *
        Nat.card (S16JointAxisRouting.routeCertificate H hH q C hp).axisSlot.slot.carrier := by
  have hgen : Nat.card (S16JointAxisRouting.routeCertificate H hH q C hp).axisSlot.slot.Source ≤
      Nat.factorial 16 := by
    rw [← Nat.card_congr
      (S16JointAxisRouting.routeCertificate H hH q C hp).axisSlot.sourceEquiv.toEquiv]
    exact action_card_le H hH q.1
  have hcar : 1 ≤
      Nat.card (S16JointAxisRouting.routeCertificate H hH q C hp).axisSlot.slot.carrier :=
    Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hpos : ∀ k : ℕ, 1 ≤ k →
      Nat.card (S16JointAxisRouting.routeCertificate H hH q C hp).axisSlot.slot.Source ≤
        Nat.factorial 16 ^ k *
          Nat.card (S16JointAxisRouting.routeCertificate H hH q C hp).axisSlot.slot.carrier := by
    intro k hk
    calc
      _ ≤ Nat.factorial 16 := hgen
      _ ≤ Nat.factorial 16 ^ k := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_right _ hcar
  cases C with
  | c2 e he =>
      rw [show BinaryS16JointOrbitData.certificateOldSupport H
          (BinaryS16DirectCertifiedOrbitProfile.OrbitCertificate.c2 e he) = 0 from rfl,
        pow_zero, one_mul]
      exact (criticalCertifiedSlot_card _ _ _).le
  | v4 e he =>
      rw [show BinaryS16JointOrbitData.certificateOldSupport H
          (BinaryS16DirectCertifiedOrbitProfile.OrbitCertificate.v4 e he) = 0 from rfl,
        pow_zero, one_mul]
      exact (criticalCertifiedSlot_card _ _ _).le
  | d8 e he =>
      rw [show BinaryS16JointOrbitData.certificateOldSupport H
          (BinaryS16DirectCertifiedOrbitProfile.OrbitCertificate.d8 e he) = 0 from rfl,
        pow_zero, one_mul]
      exact (criticalCertifiedSlot_card _ _ _).le
  | e8 e he =>
      rw [show BinaryS16JointOrbitData.certificateOldSupport H
          (BinaryS16DirectCertifiedOrbitProfile.OrbitCertificate.e8 e he) = 0 from rfl,
        pow_zero, one_mul]
      exact (criticalCertifiedSlot_card _ _ _).le
  | cyclicFour W hpoint S => exact hpos _ (by show 1 ≤ 2; omega)
  | carrier8 W hpoint S => exact hpos _ (by show 1 ≤ 4; omega)
  | carrier16 W hpoint S => exact hpos _ (by show 1 ≤ 8; omega)

end Routes

section Product

variable {N : ℕ} (H : Subgroup (Equiv.Perm (Fin (2 * N))))
  (hH : S16CanonicalCarrierProfile.ResidualSector H)

/-- The product of the slot sources is at most `(16!)^c` times the product of the carriers,
where `c` is the old support. -/
theorem prod_source_le :
    ∏ q, Nat.card (S16FusionNaturalPointChart.routeSlot H hH q).Source ≤
      Nat.factorial 16 ^ S16JointOrbitData.oldSupport H hH *
        ∏ q, Nat.card (S16FusionNaturalPointChart.routeSlot H hH q).carrier := by
  calc
    _ ≤ ∏ q : S16FusionNaturalPointChart.Occurrence H hH,
        (Nat.factorial 16 ^ S16JointOrbitData.oldSupportAt H hH q.1 *
          Nat.card (S16FusionNaturalPointChart.routeSlot H hH q).carrier) := by
      apply Finset.prod_le_prod
      intro q _
      exact routeCertificate_card_le H hH q _ rfl
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        S16JointOrbitData.occurrence_oldSupport_sum]

end Product

/-! ## The fixed-support fibre -/

theorem wordTargetOn_subgroup {ι : Type} [Fintype ι] [DecidableEq ι] (slot : ι → Slot)
    (e : BinaryCarrierOriginalLabelWordTarget.WordPointChart slot) {Cold : ℕ}
    (hnoncritical : ∃ c : Σ i, cells slot i, ∃ t, colors slot c = .inr t)
    (R : BinaryCarrierActualDecoratedProducer.Retention slot Cold)
    (K : BinaryCarrierActualDecoratedProducer.WordSource slot) :
    (BinaryCarrierOriginalLabelWordTarget.wordTargetOn slot e hnoncritical R K).2.1 =
      (BinaryCarrierOriginalLabelWordTarget.wordPhysicalTargetOn slot e K).1 :=
  rfl

section Target

variable {N : ℕ} (C : BinaryS16DirectFixedSupportClosure.SupportIndex N)

theorem target_card_eq (H : S16DirectPhysicalTarget.Actual C) :
    Nat.card (S16DirectPhysicalTarget.target C H).2.1 =
      Nat.card (S16DirectPhysicalTarget.rawTarget C H).2.1 := by
  unfold S16DirectPhysicalTarget.target
  rw [BinaryS16DirectPhysicalTarget.reindexTarget_subgroup]
  exact card_relabelSubgroup _ _

theorem rawTarget_card_eq (H : S16DirectPhysicalTarget.Actual C) :
    Nat.card (S16DirectPhysicalTarget.rawTarget C H).2.1 =
      Nat.card (carrierTransport (alphas (S16DirectPhysicalTarget.slot C H))
        (betas (S16DirectPhysicalTarget.slot C H))
        (S16DirectPhysicalTarget.wordSource C H).1) := by
  unfold S16DirectPhysicalTarget.rawTarget
  rw [wordTargetOn_subgroup, BinaryCarrierOriginalLabelEmbedding.wordPhysicalTargetOn_subgroup]
  exact Subgroup.card_map_of_injective
    (BinaryCarrierOriginalLabelEmbedding.ambientEmbedding_injective _ _)

theorem wordSource_card (H : S16DirectPhysicalTarget.Actual C) :
    Nat.card (S16DirectPhysicalTarget.wordSource C H).1 =
      Nat.card (S16DirectPhysicalTarget.subgroup C H) :=
  card_sourceAt _ _ _ _ _

/-- A positive S16 residual subgroup of old support `C` has order at most `(16!)^C` times the
order of its physical target. -/
theorem card_subgroup_le (H : S16DirectPhysicalTarget.Actual C) :
    Nat.card (S16DirectPhysicalTarget.subgroup C H) ≤
      Nat.factorial 16 ^ C.1.1 * Nat.card (S16DirectPhysicalTarget.target C H).2.1 := by
  have h5 := card_mul_card_le_carrierTransport
    (alphas (S16DirectPhysicalTarget.slot C H)) (betas (S16DirectPhysicalTarget.slot C H))
    (fun i => (S16DirectPhysicalTarget.slot C H i).alphaSurjective)
    (fun i => (S16DirectPhysicalTarget.slot C H i).betaSurjective)
    (S16DirectPhysicalTarget.wordSource C H).1
  rw [Nat.card_pi, Nat.card_pi, wordSource_card, ← rawTarget_card_eq,
    ← target_card_eq] at h5
  have h6 := prod_source_le (S16DirectPhysicalTarget.subgroup C H)
    (S16DirectPhysicalTarget.residualSector C H)
  rw [S16DirectPhysicalTarget.oldSupport_eq] at h6
  have hcar : 0 < ∏ i, Nat.card (carriers (S16DirectPhysicalTarget.slot C H) i) :=
    Finset.prod_pos (fun _ _ => Nat.card_pos)
  apply Nat.le_of_mul_le_mul_right _ hcar
  calc
    _ ≤ Nat.card (S16DirectPhysicalTarget.target C H).2.1 *
        ∏ i, Nat.card (sources (S16DirectPhysicalTarget.slot C H) i) := h5
    _ ≤ Nat.card (S16DirectPhysicalTarget.target C H).2.1 *
        (Nat.factorial 16 ^ C.1.1 *
          ∏ i, Nat.card (carriers (S16DirectPhysicalTarget.slot C H) i)) :=
      Nat.mul_le_mul_left _ h6
    _ = _ := by ring

end Target

end SymmetricSubgroupAsymptotics.OrderMoments.S16OrderComparison
