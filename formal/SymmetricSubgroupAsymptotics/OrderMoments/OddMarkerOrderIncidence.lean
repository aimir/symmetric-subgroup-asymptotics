module

public import SymmetricSubgroupAsymptotics.Markers.OddMarkerPairIntrinsicIncidence
public import SymmetricSubgroupAsymptotics.OrderMoments.OddCriticalOrderSum

@[expose] public section

/-!
# Order sums of the natural `S_3` marker family

The weighted form of `OddMarkerPairPhysicalIncidence.normalized_odd_pair_incidence`. Contracting
the `S_3` marker divides the order by `3` (`card_modelEquiv`). So the odd family of one exterior
profile, with each subgroup `H` weighted by `|H|^s`, is `3^s/3` times the binary family with one
more pair orbit, pointed at one of its `p+1` pair orbits (`normalized_profile_orderSum`).

The binary subgroups of degree `d` here have at most `d` pair orbits. Summing over the selected
profiles, the natural marker family of degree `2N+1` is at most `(2N+1)·2N·3^s/3` times the order
sum of the noncritical binary subgroups of degree `2N` (`natural_orderSum_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.OddMarkerOrderIncidence

open OddMarkerPairModelEquiv

local instance finiteSubgroups (G : Type*) [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

/-- Over a `2`-group, the contraction of a subgroup with full marker projection divides its
order by `3`. -/
theorem oddMarkerContraction_map_card_of_isPGroup {D : Type*} [Group D] [Finite D]
    (hD : IsPGroup 2 D) (H : Subgroup (OddMarkerGroup × D))
    (hfull : H.map (MonoidHom.fst OddMarkerGroup D) = ⊤) :
    Nat.card H = 3 * Nat.card (H.map (oddMarkerContraction (D := D))) := by
  have hker := oddMarker_forced_kernel_of_isPGroup hD H hfull
  have h := card_comap_of_surjective (oddMarkerContraction_surjective (D := D))
    (H.map oddMarkerContraction)
  rw [Subgroup.comap_map_eq_self hker, oddMarkerContraction_ker_card] at h
  exact h

/-- A sum over a sigma type, transported along an equivalence. -/
theorem finsum_sigma_of_equiv {A : Type*} {B : A → Type*} {C : Type*} [Finite A]
    [∀ a, Finite (B a)] (e : (Σ a, B a) ≃ C) (u : C → ℝ) (v : ∀ a, B a → ℝ)
    (h : ∀ z, u (e z) = v z.1 z.2) : ∑ᶠ c, u c = ∑ᶠ a, ∑ᶠ b, v a b := by
  rw [← finsum_comp_equiv e (f := u)]
  simp_rw [h]
  exact finsum_sigma_eq (fun z => v z.1 z.2)

section Profile

variable {α : Type} [Fintype α] (Ω : α → Type)
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (m : α → ℕ) (U : ∀ a, Subgroup (Equiv.Perm (Ω a))) (p : ℕ)

local instance oddPhysicalOnFinite (X : Type) [Finite X] :
    Finite (OddMarkerPairProfileUnion.OddPhysicalOn Ω U m p X) :=
  Finite.of_injective
    (fun H : OddMarkerPairProfileUnion.OddPhysicalOn Ω U m p X =>
      (H.val : Set (Equiv.Perm X)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance binaryPhysicalOnFinite (q : ℕ) (X : Type) [Finite X] :
    Finite (BinaryDuplicatePairProfileUnion.PhysicalOn Ω U m q X) :=
  Finite.of_injective
    (fun H : BinaryDuplicatePairProfileUnion.PhysicalOn Ω U m q X =>
      (H.val : Set (Equiv.Perm X)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

/-- A model with an `S_3` marker has three times the order of its contracted binary model. -/
theorem card_modelEquiv (hU : ∀ a, IsPGroup 2 (U a)) (K : OddModel Ω m U p) :
    Nat.card K.1 = 3 * Nat.card (modelEquiv Ω m U p hU K).1 := by
  set H := mappedFamilyEquiv (oddProductEquiv Ω m U p)
    (OrbitProfileProductFull (OddMultiplicity m p) (OddAction Ω U))
    (MarkerFull Ω m U p) (oddProduct_full_iff Ω m U p)
    ((orbitProfileProductFullEquiv (OddMultiplicity m p) (OddAction Ω U)).symm K) with hH
  have hHval : H.1 = (K.1.comap (orbitProfileProductAction (OddMultiplicity m p)
      (OddAction Ω U))).map (oddProductEquiv Ω m U p).toMonoidHom := rfl
  have hK : Nat.card K.1 = Nat.card H.1 := by
    rw [hHval, Subgroup.card_map_of_injective (oddProductEquiv Ω m U p).injective]
    have hle := orbitProfileFull_le_product_range K.2
    conv_lhs => rw [← Subgroup.map_comap_eq_self hle]
    rw [Subgroup.card_map_of_injective
      (orbitProfileProductAction_injective (OddMultiplicity m p) (OddAction Ω U))]
  have himage : (modelEquiv Ω m U p hU K).1 =
      ((H.1.map (oddMarkerContraction (D := BaseOriginal Ω m U p))).map
        (binaryProductEquiv Ω m U p).toMonoidHom).map
        (orbitProfileProductAction (RepeatedMarkerMergedProfile.multiplicity m (p+1))
          (BaseAction Ω U)) := rfl
  rw [hK, himage, Subgroup.card_map_of_injective
      (orbitProfileProductAction_injective (RepeatedMarkerMergedProfile.multiplicity m (p+1))
        (BaseAction Ω U)),
    Subgroup.card_map_of_injective (binaryProductEquiv Ω m U p).injective]
  exact oddMarkerContraction_map_card_of_isPGroup
    (orbitProfileProduct_isPGroup (BaseMultiplicity m p) (BaseAction Ω U)
      (baseAction_isPGroup Ω U hU)) H.1 H.2.1

/-- The weighted form of `OddMarkerPairModelEquiv.model_card`. -/
theorem oddModel_orderSum (hU : ∀ a, IsPGroup 2 (U a)) (s : ℕ) :
    ∑ᶠ K : OddModel Ω m U p, (Nat.card K.1 : ℝ) ^ s =
      (3 : ℝ) ^ s * ∑ᶠ J : BinaryModel Ω m U p, (Nat.card J.1 : ℝ) ^ s := by
  rw [← finsum_comp_equiv (modelEquiv Ω m U p hU)
      (f := fun J : BinaryModel Ω m U p => (Nat.card J.1 : ℝ) ^ s),
    mul_finsum]
  apply finsum_congr
  intro K
  rw [card_modelEquiv Ω m U p hU K]
  push_cast
  ring

theorem exteriorDenominator_pos :
    (0 : ℝ) < (RepeatedMarkerMergedProfile.exteriorDenominator Ω m U : ℝ) := by
  have h : (0 : ℚ) < RepeatedMarkerMergedProfile.exteriorDenominator Ω m U := by
    unfold RepeatedMarkerMergedProfile.exteriorDenominator
    apply Finset.prod_pos
    intro a _
    exact mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _)
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
  exact_mod_cast h

/-- The weighted form of `OddMarkerPairPhysicalIncidence.oddPhysical_card`. -/
theorem oddPhysicalOn_orderSum (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) {X : Type}
    (e : OddMarkerPairPhysicalIncidence.OddModelPoints Ω m p ≃ X) (s : ℕ) :
    ∑ᶠ H : OddMarkerPairProfileUnion.OddPhysicalOn Ω U m p X, (Nat.card H.1 : ℝ) ^ s =
      ((3 + 2*p + RepeatedMarkerMergedProfile.exteriorDegree Ω m).factorial : ℝ) *
        (∑ᶠ K : OddModel Ω m U p, (Nat.card K.1 : ℝ) ^ s) /
        (6 * 2 ^ p * p.factorial *
          (RepeatedMarkerMergedProfile.exteriorDenominator Ω m U : ℝ)) := by
  have h := assembledOrbitProfileOn_invariantSum
    (P := OrbitProfileFull (OddAction Ω U) (m := OddMultiplicity m p) 1) e (fun _ h => h)
    (orbitProfileFull_family_natural (OddMultiplicity m p) (OddAction Ω U))
    (OddMarkerPairProfileUnion.oddAction_transitive Ω U htrans)
    (OddMarkerPairProfileUnion.oddAction_separated Ω U hU htrans hsep hdegree)
    (orderWeight_isGroupInvariant s)
  have hdeg : (∑ i, OddMultiplicity m p i * Fintype.card (OddPoints Ω i)) =
      3 + 2*p + RepeatedMarkerMergedProfile.exteriorDegree Ω m := by
    rw [RepeatedOddMarkerPhysicalProfile.physicalDegree,
      RepeatedMarkerMergedProfile.degree Ω m p]
    omega
  have h1 := RepeatedOddMarkerPhysicalProfile.originalDenominator
    (BasePoints Ω) (BaseMultiplicity m p) (BaseAction Ω U) 1
  unfold RepeatedOddMarkerPhysicalProfile.exteriorDenominator at h1
  rw [RepeatedMarkerMergedProfile.denominator Ω m U p] at h1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h1
  have h2 := congrArg (fun x : ℚ => (x : ℝ)) h1
  push_cast at h2
  rw [hdeg, h2] at h
  rw [show (6 : ℝ) * 2 ^ p * p.factorial *
      (RepeatedMarkerMergedProfile.exteriorDenominator Ω m U : ℝ) =
      6 * (2 ^ p * p.factorial *
        (RepeatedMarkerMergedProfile.exteriorDenominator Ω m U : ℝ)) by ring]
  exact h

/-- The weighted form of `BinaryDuplicatePairProfile.physical_card`. -/
theorem binaryPhysicalOn_orderSum
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (q : ℕ) {X : Type}
    (e : RepeatedMarkerMergedProfile.ModelPoints Ω m q ≃ X) (s : ℕ) :
    ∑ᶠ H : BinaryDuplicatePairProfileUnion.PhysicalOn Ω U m q X, (Nat.card H.1 : ℝ) ^ s =
      ((2*q + RepeatedMarkerMergedProfile.exteriorDegree Ω m).factorial : ℝ) *
        (∑ᶠ K : BinaryDuplicatePairProfile.Model Ω m U q, (Nat.card K.1 : ℝ) ^ s) /
        (2 ^ q * q.factorial * (RepeatedMarkerMergedProfile.exteriorDenominator Ω m U : ℝ)) := by
  have h := assembledOrbitProfileOn_invariantSum
    (P := OrbitProfileFull (RepeatedMarkerMergedProfile.action Ω U)
      (m := RepeatedMarkerMergedProfile.multiplicity m q) 1) e (fun _ h => h)
    (orbitProfileFull_family_natural (RepeatedMarkerMergedProfile.multiplicity m q)
      (RepeatedMarkerMergedProfile.action Ω U))
    (RepeatedMarkerMergedProfile.action_transitive Ω U htrans)
    (RepeatedMarkerMergedProfile.action_separated Ω U hsep hdegree)
    (orderWeight_isGroupInvariant s)
  have h1 := RepeatedMarkerMergedProfile.denominator Ω m U q
  have h2 := congrArg (fun x : ℚ => (x : ℝ)) h1
  push_cast at h2
  rw [RepeatedMarkerMergedProfile.degree Ω m q, h2] at h
  exact h

/-- The weighted one-third incidence on one exterior profile: the odd family has `3^s/3` times
the order sum of the binary family with one more pair orbit, pointed at a pair orbit. -/
theorem normalized_profile_orderSum (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (d : ℕ)
    (hd : 2*(p+1) + RepeatedMarkerMergedProfile.exteriorDegree Ω m = d) (s : ℕ) :
    (∑ᶠ H : OddMarkerPairProfileUnion.OddPhysicalOn Ω U m p (Fin (d+1)),
        (Nat.card H.1 : ℝ) ^ s) / (d+1).factorial =
      (3 : ℝ) ^ s / 3 * (p+1) *
        ((∑ᶠ H : BinaryDuplicatePairProfileUnion.PhysicalOn Ω U m (p+1) (Fin d),
          (Nat.card H.1 : ℝ) ^ s) / d.factorial) := by
  rw [oddPhysicalOn_orderSum Ω m U p hU htrans hsep hdegree
      (OddMarkerPairProfileUnion.oddFinChart Ω m p d hd) s,
    binaryPhysicalOn_orderSum Ω m U htrans hsep hdegree (p+1)
      (BinaryDuplicatePairProfileUnion.finChart Ω m (p+1) d hd) s,
    oddModel_orderSum Ω m U p hU s,
    show 3 + 2*p + RepeatedMarkerMergedProfile.exteriorDegree Ω m = d+1 by omega, hd,
    show ((p+1).factorial : ℝ) = (p+1) * p.factorial by
      rw [Nat.factorial_succ]; push_cast; ring]
  have hE := exteriorDenominator_pos Ω m U
  have hf (k : ℕ) : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Profile

section Union

variable {α : Type} [Fintype α] (Ω : α → Type)
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    (U : ∀ a, Subgroup (Equiv.Perm (Ω a)))

local instance oddPhysicalOnFinite' (m : α → ℕ) (p : ℕ) (X : Type) [Finite X] :
    Finite (OddMarkerPairProfileUnion.OddPhysicalOn Ω U m p X) :=
  Finite.of_injective
    (fun H : OddMarkerPairProfileUnion.OddPhysicalOn Ω U m p X =>
      (H.val : Set (Equiv.Perm X)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance binaryPhysicalOnFinite' (m : α → ℕ) (q : ℕ) (X : Type) [Finite X] :
    Finite (BinaryDuplicatePairProfileUnion.PhysicalOn Ω U m q X) :=
  Finite.of_injective
    (fun H : BinaryDuplicatePairProfileUnion.PhysicalOn Ω U m q X =>
      (H.val : Set (Equiv.Perm X)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance oddSelectedFinite (d : ℕ)
    (S : Finset (BinaryDuplicatePairProfileUnion.Profile (α := α))) :
    Finite (OddMarkerPairProfileUnion.OddSelectedFamily Ω U d S) :=
  Finite.of_injective
    (fun H : OddMarkerPairProfileUnion.OddSelectedFamily Ω U d S =>
      (H.val : Set (Equiv.Perm (Fin (d+1)))))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance binarySelectedFinite (k d : ℕ)
    (S : Finset (BinaryDuplicatePairProfileUnion.Profile (α := α))) :
    Finite (BinaryDuplicatePairProfileUnion.SelectedFamily Ω U k d S) :=
  Finite.of_injective
    (fun H : BinaryDuplicatePairProfileUnion.SelectedFamily Ω U k d S =>
      (H.val : Set (Equiv.Perm (Fin d))))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

/-- The weighted form of `OddMarkerPairProfileUnion.normalized_selected_incidence`, with the
pair-orbit count of each selected profile bounded by the degree. -/
theorem selected_orderSum_le (d : ℕ)
    (S : Finset (BinaryDuplicatePairProfileUnion.Profile (α := α)))
    (hsize : ∀ t ∈ S, 2*(t.1+1) + RepeatedMarkerMergedProfile.exteriorDegree Ω t.2 = d)
    (hU : ∀ a, IsPGroup 2 (U a))
    (htrans : ∀ a (x y : Ω a), ∃ u : U a, (u : Equiv.Perm (Ω a)) x = y)
    (hsep : OrbitActionTypesSeparated Ω U)
    (hdegree : ∀ a, Fintype.card (Ω a) ≠ 2) (s : ℕ) :
    ∑ᶠ H : OddMarkerPairProfileUnion.OddSelectedFamily Ω U d S, (Nat.card H.1 : ℝ) ^ s ≤
      ((d+1) * d * ((3 : ℝ) ^ s / 3)) *
        ∑ᶠ H : BinaryDuplicatePairProfileUnion.SelectedFamily Ω U 1 d S,
          (Nat.card H.1 : ℝ) ^ s := by
  have hodd : ∑ᶠ H : OddMarkerPairProfileUnion.OddSelectedFamily Ω U d S,
      (Nat.card H.1 : ℝ) ^ s =
      ∑ᶠ t : S, ∑ᶠ H : OddMarkerPairProfileUnion.OddPhysicalOn Ω U t.val.2 t.val.1 (Fin (d+1)),
        (Nat.card H.1 : ℝ) ^ s :=
    finsum_sigma_of_equiv
      (OddMarkerPairProfileUnion.oddSelectedSigmaEquiv Ω U d S hU htrans hsep hdegree)
      (fun H => (Nat.card H.1 : ℝ) ^ s) (fun _ H => (Nat.card H.1 : ℝ) ^ s)
      (fun z => by
        have hz : (OddMarkerPairProfileUnion.oddSelectedSigmaEquiv Ω U d S hU htrans hsep
          hdegree z).val = z.2.val := rfl
        simp only [hz])
  have hbin : ∑ᶠ H : BinaryDuplicatePairProfileUnion.SelectedFamily Ω U 1 d S,
      (Nat.card H.1 : ℝ) ^ s =
      ∑ᶠ t : S, ∑ᶠ H : BinaryDuplicatePairProfileUnion.PhysicalOn Ω U t.val.2 (t.val.1+1) (Fin d),
        (Nat.card H.1 : ℝ) ^ s :=
    finsum_sigma_of_equiv
      (BinaryDuplicatePairProfileUnion.selectedSigmaEquiv Ω U 1 d S htrans hsep hdegree)
      (fun H => (Nat.card H.1 : ℝ) ^ s) (fun _ H => (Nat.card H.1 : ℝ) ^ s)
      (fun z => by simp only [BinaryDuplicatePairProfileUnion.selectedSigmaEquiv_val])
  rw [hodd, hbin, mul_finsum]
  apply finsum_le_finsum_of_le
  intro t
  have hsz := hsize t.val t.property
  have h := normalized_profile_orderSum Ω t.val.2 U t.val.1 hU htrans hsep hdegree d hsz s
  have hf : (0 : ℝ) < (d+1).factorial := by positivity
  have hfd : ((d+1).factorial : ℝ) = (d+1) * d.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfd' : (0 : ℝ) < d.factorial := by positivity
  rw [div_eq_iff hf.ne'] at h
  rw [h, hfd]
  have hp : ((t.val.1 : ℝ) + 1) ≤ d := by
    have : t.val.1 + 1 ≤ d := by omega
    exact_mod_cast this
  have hB : 0 ≤ ∑ᶠ H : BinaryDuplicatePairProfileUnion.PhysicalOn Ω U t.val.2 (t.val.1+1) (Fin d),
      (Nat.card H.1 : ℝ) ^ s := finsum_nonneg fun _ => by positivity
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ s / 3 := by positivity
  calc
    (3 : ℝ) ^ s / 3 * ((t.val.1 : ℝ) + 1) *
        ((∑ᶠ H : BinaryDuplicatePairProfileUnion.PhysicalOn Ω U t.val.2 (t.val.1+1) (Fin d),
          (Nat.card H.1 : ℝ) ^ s) / d.factorial) * ((d+1) * d.factorial) =
      ((d+1) * ((t.val.1 : ℝ) + 1) * ((3 : ℝ) ^ s / 3)) *
        ∑ᶠ H : BinaryDuplicatePairProfileUnion.PhysicalOn Ω U t.val.2 (t.val.1+1) (Fin d),
          (Nat.card H.1 : ℝ) ^ s := by
      field_simp
    _ ≤ ((d+1) * d * ((3 : ℝ) ^ s / 3)) *
        ∑ᶠ H : BinaryDuplicatePairProfileUnion.PhysicalOn Ω U t.val.2 (t.val.1+1) (Fin d),
          (Nat.card H.1 : ℝ) ^ s := by
      apply mul_le_mul_of_nonneg_right _ hB
      apply mul_le_mul_of_nonneg_right _ h3
      exact mul_le_mul_of_nonneg_left hp (by positivity)

end Union

section Intrinsic

open OddMarkerPairIntrinsicIncidence

local instance naturalFinite (N : ℕ) : Finite (NaturalMarkerFamily N) :=
  Finite.of_injective
    (fun H : NaturalMarkerFamily N => (H.val : Set (Equiv.Perm (Fin (2*N+1)))))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance targetFinite (N : ℕ) : Finite (TargetFamily N) :=
  Finite.of_injective
    (fun H : TargetFamily N => (H.val : Set (Equiv.Perm (Fin (2*N)))))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

local instance noncriticalFinite (N : ℕ) : Finite (NoncriticalBinarySubgroups N) :=
  Finite.of_injective
    (fun H : NoncriticalBinarySubgroups N => (H.val : Set (Equiv.Perm (Fin (2*N)))))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

theorem exteriorAction_isPGroup (N : ℕ) :
    ∀ i, IsPGroup 2 (ExteriorAction N i) := by
  intro i
  cases i with
  | inl _ => exact BinaryFourPairIntrinsicTarget.criticalAction_isPGroup .e8
  | inr a => exact BinaryResidualOrbitMenu.action_isPGroup (2*N) a

/-- The natural `S_3` marker family of degree `2N+1`, weighted by `|H|^s`, is at most
`(2N+1)·2N·3^s/3` times the order sum of the noncritical binary subgroups of degree `2N`. -/
theorem natural_orderSum_le (N s : ℕ) :
    ∑ᶠ H : NaturalMarkerFamily N, (Nat.card H.1 : ℝ) ^ s ≤
      (((2*N+1 : ℕ) : ℝ) * ((2*N : ℕ) : ℝ) * ((3 : ℝ) ^ s / 3)) *
        ∑ᶠ H : NoncriticalBinarySubgroups N, (Nat.card H.1 : ℝ) ^ s := by
  have h := selected_orderSum_le (ExteriorPoints N) (ExteriorAction N) (2*N) (selector N)
    (selector_size N) (exteriorAction_isPGroup N)
    (BinaryFourPairProfileIncidence.ext_transitive
      (BinaryResidualOrbitMenu.points (2*N))
      (BinaryResidualOrbitMenu.action (2*N))
      (BinaryResidualOrbitMenu.action_transitive (2*N)))
    (BinaryResidualOrbitMenu.e8_residual_separated (2*N))
    (BinaryFourPairProfileIncidence.ext_degree_ne_two
      (BinaryResidualOrbitMenu.points (2*N))
      (BinaryResidualOrbitMenu.point_card_ne_two (2*N))) s
  have htarget : ∑ᶠ H : TargetFamily N, (Nat.card H.1 : ℝ) ^ s ≤
      ∑ᶠ H : NoncriticalBinarySubgroups N, (Nat.card H.1 : ℝ) ^ s :=
    finsum_le_of_injective (targetEmbedding N).injective (fun _ => by positivity)
      (fun _ => le_rfl)
  refine h.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left htarget (by positivity)

end Intrinsic

end SymmetricSubgroupAsymptotics.OrderMoments.OddMarkerOrderIncidence

end
