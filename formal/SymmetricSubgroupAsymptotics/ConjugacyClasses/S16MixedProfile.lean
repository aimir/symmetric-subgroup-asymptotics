module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.S16TailMenu
public import SymmetricSubgroupAsymptotics.Binary.S16.BinaryS16JointOrbitData
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierMixedProfile

@[expose] public section

/-!
# S16 residual subgroups as mixed profiles

Label each orbit of an S16 residual subgroup by its certificate: a critical certificate by its
critical kind, and a `cyclicFour`, `carrier8` or `carrier16` certificate by its own action in the
tail menu. The certificate charts then make the subgroup full on the mixed profile `(p, m)` of
these labels (`exists_mixedProfile`). The critical rank of `p` and the old support add up to the
half-degree, and the tail half-support of `m` is the old support.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.S16MixedProfile

open S16TailMenu BinaryS16CanonicalCarrierProfile BinaryS16DirectCertifiedOrbitProfile
open BinaryS16JointOrbitData

instance (w : TailWidth) : NeZero w.degree := ⟨by cases w <;> decide⟩

/-- The labels of the mixed profile: the four critical kinds and the tail menu. -/
abbrev MixedLabel := CriticalActionKind ⊕ TailAction

abbrev mixedPoints : MixedLabel → Type := BinaryCarrierMixedProfile.points tailPoints

abbrev mixedAction : (i : MixedLabel) → Subgroup (Equiv.Perm (mixedPoints i)) :=
  BinaryCarrierMixedProfile.action tailPoints tailActionSubgroup

/-! ### Profiles from multiplicities -/

/-- Half the degree of a critical kind. -/
def kindParameter : CriticalActionKind → ℕ
  | .c2 => 1
  | .v4 => 2
  | .d8 => 2
  | .e8 => 4

/-- Half the degree of a critical label, and zero on the tail. -/
def criticalWeight : MixedLabel → ℕ
  | .inl k => kindParameter k
  | .inr _ => 0

/-- The degree of a tail label, and zero on the critical kinds. -/
def tailWeight : MixedLabel → ℕ
  | .inl _ => 0
  | .inr i => i.1.degree

/-- The critical profile of a multiplicity function. -/
def profileOf (M : MixedLabel → ℕ) : CriticalProfile :=
  ⟨M (.inl .c2), M (.inl .v4), M (.inl .d8), M (.inl .e8)⟩

/-- The tail profile of a multiplicity function. -/
def tailOf (M : MixedLabel → ℕ) : TailAction → ℕ := fun i ↦ M (.inr i)

theorem multiplicity_profileOf (M : MixedLabel → ℕ) :
    BinaryCarrierMixedProfile.multiplicity (profileOf M) (tailOf M) = M := by
  funext i
  rcases i with k | i
  · cases k <;> rfl
  · rfl

theorem univ_criticalActionKind :
    (Finset.univ : Finset CriticalActionKind) = {.c2, .v4, .d8, .e8} := by
  ext k
  cases k <;> simp

theorem sum_criticalWeight (M : MixedLabel → ℕ) :
    ∑ i, M i * criticalWeight i = (profileOf M).rank := by
  rw [Fintype.sum_sum_type]
  simp only [criticalWeight, mul_zero, Finset.sum_const_zero, add_zero]
  rw [univ_criticalActionKind]
  simp [kindParameter, profileOf, CriticalProfile.rank]
  ring

theorem sum_tailWeight (M : MixedLabel → ℕ) :
    ∑ i, M i * tailWeight i = ∑ i, tailOf M i * i.1.degree := by
  rw [Fintype.sum_sum_type]
  simp only [tailWeight, mul_zero, Finset.sum_const_zero, zero_add]
  rfl

/-! ### Labels and charts from the certificates -/

section Certificates

variable {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))

/-- The label of a certificate: its critical kind, or its action in the tail menu. -/
def certificateLabel {o : Orbit H} : OrbitCertificate H o → MixedLabel
  | .c2 _ _ => .inl .c2
  | .v4 _ _ => .inl .v4
  | .d8 _ _ => .inl .d8
  | .e8 _ _ => .inl .e8
  | .cyclicFour _ _ R => .inr (fourTail R)
  | .carrier8 _ _ R => .inr (eightTail R)
  | .carrier16 _ _ R => .inr (sixteenTail R)

/-- The exact chart of a certificate, for the action of its label. -/
def certificateChart {o : Orbit H} (C : OrbitCertificate H o) :
    ExactOrbitChart H o (mixedPoints (certificateLabel H C))
      (mixedAction (certificateLabel H C)) := by
  cases C with
  | c2 e he => exact ⟨e, he⟩
  | v4 e he => exact ⟨e, he⟩
  | d8 e he => exact ⟨e, he⟩
  | e8 e he => exact ⟨e, he⟩
  | cyclicFour W hpoint R =>
      exact ExactOrbitChart.transport H hpoint
        ⟨FusionActualOrbitCharts.orbitEquiv H W.point W.orbit_card, smallWitness_image_eq H W⟩
  | carrier8 W hpoint R =>
      exact ExactOrbitChart.transport H hpoint
        ⟨FusionActualOrbitCharts.orbitEquiv H W.point W.orbit_card, witnessEight_image_eq H W⟩
  | carrier16 W hpoint R =>
      exact ExactOrbitChart.transport H hpoint
        ⟨FusionActualOrbitCharts.orbitEquiv H W.point W.orbit_card, witnessSixteen_image_eq H W⟩

theorem certificateParameter_eq {o : Orbit H} (C : OrbitCertificate H o) :
    certificateParameter H C =
      criticalWeight (certificateLabel H C) + certificateOldSupport H C := by
  cases C <;> rfl

theorem tailWeight_eq {o : Orbit H} (C : OrbitCertificate H o) :
    tailWeight (certificateLabel H C) = 2 * certificateOldSupport H C := by
  cases C <;> rfl

end Certificates

/-! ### The mixed profile of a residual subgroup -/

section Residual

variable {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (hH : ResidualSector H)

include hH in
/-- The orbit data labelled by the certificates. -/
def mixedData : OrbitProfileFromOrbits.Data H mixedAction where
  label o := certificateLabel H (profile H hH o)
  pointEquiv o := (certificateChart H (profile H hH o)).pointEquiv
  image_eq o := (certificateChart H (profile H hH o)).image_eq

/-- A sum over the orbits of a function of their labels, grouped by label. -/
theorem sum_label (f : MixedLabel → ℕ) :
    ∑ o : Orbit H, f ((mixedData H hH).label o) =
      ∑ i, (mixedData H hH).multiplicity i * f i := by
  rw [← (mixedData H hH).orbitIndex.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin ((mixedData H hH).multiplicity i)) :
      (mixedData H hH).label ((mixedData H hH).orbitIndex ⟨i, j⟩) = i :=
    ((mixedData H hH).occurrence i j).2
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Residual

/-- A residual subgroup on `2N` points is full on a mixed profile `(p, m)` whose critical rank and
old support add up to `N`, and whose tail half-support is the old support. -/
theorem exists_mixedProfile {N : ℕ} (H : Subgroup (Equiv.Perm (Fin (2 * N))))
    (hH : ResidualSector H) :
    ∃ p : CriticalProfile, ∃ m : TailAction → ℕ,
      p.rank + oldSupport H hH = N ∧
      ∑ i, m i * i.1.degree = 2 * oldSupport H hH ∧
      ∃ e : OrbitProfilePoints mixedPoints (BinaryCarrierMixedProfile.multiplicity p m) ≃
          Fin (2 * N),
        OrbitProfileFullOn mixedAction e H := by
  have hsplit : ∑ o : Orbit H, criticalWeight ((mixedData H hH).label o) +
      oldSupport H hH = N := by
    refine Eq.trans ?_ (parameter_sum H hH)
    rw [oldSupport, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ ↦ (certificateParameter_eq H (profile H hH o)).symm
  have htail : ∑ o : Orbit H, tailWeight ((mixedData H hH).label o) = 2 * oldSupport H hH := by
    rw [oldSupport, Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ ↦ tailWeight_eq H (profile H hH o)
  rw [sum_label, sum_criticalWeight] at hsplit
  rw [sum_label, sum_tailWeight] at htail
  refine ⟨profileOf (mixedData H hH).multiplicity, tailOf (mixedData H hH).multiplicity,
    hsplit, htail, ?_⟩
  rw [multiplicity_profileOf]
  exact ⟨(mixedData H hH).chart, (mixedData H hH).chart_full⟩

end SymmetricSubgroupAsymptotics.S16MixedProfile
