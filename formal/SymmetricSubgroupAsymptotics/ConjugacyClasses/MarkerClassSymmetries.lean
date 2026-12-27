module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OrbitSums
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.SymmetrySubgroupOrbits
public import SymmetricSubgroupAsymptotics.Markers.RepeatedMarkerCompleteProfile

@[expose] public section

/-!
# Symmetries of the rest of a marker profile

A marker profile consists of fixed points, natural `S₃` orbits (the markers), pairs and exterior
actions. The pairs and the exterior form the rest profile. A symmetry of the rest profile extends
by the identity to a symmetry of the complete profile (`sourceHom`), and to a symmetry of the
merged profile whose `q` new pairs come before the old ones (`mergedHom`). Both extensions are
homomorphisms, since the coordinates of a product are the product of the coordinates
(`coordinatePerm_mul`). Through them the rest symmetries act on the full models of both
profiles (`fullModelAction`). The merged extension is injective, and the merged symmetries have
`2^q (q+p)!/p!` times as many elements (`card_mergedSymmetries_div`), so an orbit sum of the rest
symmetries is at most that factor times the orbit sum of the merged symmetries
(`orbitSum_merged_le`).

A map that sends orbits into orbits and distinct orbits to distinct orbits bounds the orbit sum
of the source by the orbit sum of the target (`orbitSum_le_of_orbit_injective`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SymmetricSubgroupAsymptotics

open MulAction OrderMoments

section OrbitInjective

variable {A Y : Type*} [Group A] [MulAction A Y]

/-- A map sending orbits into orbits, and distinct orbits to distinct orbits. The source's orbit
sum of the pulled back weight is at most the target's orbit sum. -/
theorem orbitSum_le_of_orbit_injective {A' Y' : Type*} [Group A'] [MulAction A' Y'] [Finite A]
    [Finite Y] [Finite A'] [Finite Y'] (f : Y → Y')
    (hf : ∀ (a : A) y, f (a • y) ∈ orbit A' (f y))
    (hinj : ∀ y y', f y ∈ orbit A' (f y') → y ∈ orbit A y')
    {w' : Y' → ℝ} (hw' : ∀ (a' : A') y', w' (a' • y') = w' y') (hnonneg : ∀ y', 0 ≤ w' y') :
    orbitSum A (fun y ↦ w' (f y)) ≤ orbitSum A' w' := by
  haveI : Finite (orbitRel.Quotient A' Y') := Quotient.finite _
  have hw : ∀ (a : A) y, w' (f (a • y)) = w' (f y) := fun a y ↦
    eq_of_orbitRel hw' (orbitRel_apply.mpr (hf a y))
  rw [orbitSum_eq hw, orbitSum_eq hw']
  let φ : orbitRel.Quotient A Y → orbitRel.Quotient A' Y' := fun q ↦ Quotient.mk'' (f q.out)
  have hφ : Function.Injective φ := by
    intro q q' h
    rw [← Quotient.out_eq' q, ← Quotient.out_eq' q']
    apply Quotient.sound'
    apply orbitRel_apply.mpr
    apply hinj
    exact orbitRel_apply.mp (Quotient.exact' h)
  refine finsum_le_of_injective hφ (fun q' ↦ hnonneg q'.out) fun q ↦ ?_
  have h : orbitRel A' Y' (φ q).out (f q.out) := by
    apply Quotient.exact'
    rw [Quotient.out_eq']
  rw [eq_of_orbitRel hw' h]

end OrbitInjective

section Coordinates

variable {ι : Type*} {Ω : ι → Type*} {m : ι → ℕ} {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}

/-- The coordinates of the product of two symmetries. -/
def coordinateMul (c d : OrbitProfileCoordinates Ω m U) : OrbitProfileCoordinates Ω m U :=
  (fun i ↦ c.1 i * d.1 i, fun i j ↦ c.2 i (d.1 i j) * d.2 i j)

theorem coordinatePerm_mul (c d : OrbitProfileCoordinates Ω m U) :
    orbitProfileCoordinatePerm (coordinateMul c d) =
      orbitProfileCoordinatePerm c * orbitProfileCoordinatePerm d := by
  apply Equiv.ext
  rintro ⟨i, j, x⟩
  rfl

variable [∀ i, Nonempty (Ω i)]

theorem symmetriesEquiv_symm_mul (w w' : orbitProfileSymmetries Ω m U) :
    (orbitProfileSymmetriesEquiv Ω m U).symm (w * w') =
      coordinateMul ((orbitProfileSymmetriesEquiv Ω m U).symm w)
        ((orbitProfileSymmetriesEquiv Ω m U).symm w') := by
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  change ((w * w' : orbitProfileSymmetries Ω m U) : Equiv.Perm (OrbitProfilePoints Ω m)) =
    orbitProfileCoordinatePerm (coordinateMul _ _)
  rw [coordinatePerm_mul]
  have h1 : orbitProfileCoordinatePerm ((orbitProfileSymmetriesEquiv Ω m U).symm w) =
      (w : Equiv.Perm (OrbitProfilePoints Ω m)) :=
    congrArg Subtype.val ((orbitProfileSymmetriesEquiv Ω m U).apply_symm_apply w)
  have h2 : orbitProfileCoordinatePerm ((orbitProfileSymmetriesEquiv Ω m U).symm w') =
      (w' : Equiv.Perm (OrbitProfilePoints Ω m)) :=
    congrArg Subtype.val ((orbitProfileSymmetriesEquiv Ω m U).apply_symm_apply w')
  rw [h1, h2]
  rfl

variable {κ : Type*} {Ω' : κ → Type*} [∀ k, Nonempty (Ω' k)] {m' : κ → ℕ}
  {U' : ∀ k, Subgroup (Equiv.Perm (Ω' k))}

/-- A map of coordinates compatible with products, as a homomorphism of the symmetry groups. -/
def symmetriesHom (F : OrbitProfileCoordinates Ω m U → OrbitProfileCoordinates Ω' m' U')
    (hF : ∀ c d, F (coordinateMul c d) = coordinateMul (F c) (F d)) :
    orbitProfileSymmetries Ω m U →* orbitProfileSymmetries Ω' m' U' :=
  MonoidHom.mk' (fun w ↦ orbitProfileSymmetriesEquiv Ω' m' U'
      (F ((orbitProfileSymmetriesEquiv Ω m U).symm w))) fun w w' ↦ by
    apply Subtype.ext
    change orbitProfileCoordinatePerm (F ((orbitProfileSymmetriesEquiv Ω m U).symm (w * w'))) =
      orbitProfileCoordinatePerm (F ((orbitProfileSymmetriesEquiv Ω m U).symm w)) *
        orbitProfileCoordinatePerm (F ((orbitProfileSymmetriesEquiv Ω m U).symm w'))
    rw [symmetriesEquiv_symm_mul, hF, coordinatePerm_mul]

theorem symmetriesHom_coe (F : OrbitProfileCoordinates Ω m U → OrbitProfileCoordinates Ω' m' U')
    (hF : ∀ c d, F (coordinateMul c d) = coordinateMul (F c) (F d))
    (w : orbitProfileSymmetries Ω m U) :
    ((symmetriesHom F hF w : orbitProfileSymmetries Ω' m' U') :
        Equiv.Perm (OrbitProfilePoints Ω' m')) =
      orbitProfileCoordinatePerm (F ((orbitProfileSymmetriesEquiv Ω m U).symm w)) :=
  rfl

theorem symmetriesHom_injective
    (F : OrbitProfileCoordinates Ω m U → OrbitProfileCoordinates Ω' m' U')
    (hF : ∀ c d, F (coordinateMul c d) = coordinateMul (F c) (F d))
    (hFinj : Function.Injective F) :
    Function.Injective (symmetriesHom F hF) := by
  intro w w' h
  apply (orbitProfileSymmetriesEquiv Ω m U).symm.injective
  apply hFinj
  exact (orbitProfileSymmetriesEquiv Ω' m' U').injective h

end Coordinates

section FullModels

variable {ι : Type*} {Ω : ι → Type*} [∀ i, Nonempty (Ω i)] {m : ι → ℕ}
  {U : ∀ i, Subgroup (Equiv.Perm (Ω i))}

/-- The full models of a profile, acted on by relabelling through a homomorphism into its
symmetries. -/
@[instance_reducible]
def fullModelAction {A : Type*} [Group A] (θ : A →* orbitProfileSymmetries Ω m U) :
    MulAction A {K // OrbitProfileFull (m := m) U 1 K} :=
  letI := orbitProfileSymmetriesAction (orbitProfileFull_family_natural m U)
  MulAction.compHom _ θ

theorem fullModelAction_smul_val {A : Type*} [Group A] (θ : A →* orbitProfileSymmetries Ω m U)
    (a : A) (K : {K // OrbitProfileFull (m := m) U 1 K}) :
    (@HSMul.hSMul _ _ _ (@instHSMul _ _ (fullModelAction θ).toSMul) a K).val =
      relabelSubgroup ((θ a : orbitProfileSymmetries Ω m U) :
        Equiv.Perm (OrbitProfilePoints Ω m)) K.val :=
  rfl

/-- An orbit sum through an injective homomorphism is at most the index times the orbit sum of
all the symmetries. -/
theorem orbitSum_fullModel_le_index [Finite ι] [∀ i, Finite (Ω i)] {A : Type*} [Group A]
    [Finite A] (θ : A →* orbitProfileSymmetries Ω m U) (hθ : Function.Injective θ)
    {w : {K // OrbitProfileFull (m := m) U 1 K} → ℝ} (hw : ∀ K, 0 ≤ w K) :
    @orbitSum A _ _ (fullModelAction θ) w ≤
      (Nat.card (orbitProfileSymmetries Ω m U) : ℝ) / Nat.card A *
        @orbitSum (orbitProfileSymmetries Ω m U) _ _
          (orbitProfileSymmetriesAction (orbitProfileFull_family_natural m U)) w := by
  letI := fullModelAction θ
  letI := orbitProfileSymmetriesAction (orbitProfileFull_family_natural m U)
  haveI := finite_subgroup_perm (X := OrbitProfilePoints Ω m)
  have h := orbitSum_le_of_equivariant (A := A) θ hθ id (fun a K ↦ rfl) 1
    (fun K' ↦ Finite.card_le_one_iff_subsingleton.mpr
      ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩) (w := w) (w' := w) hw (fun K ↦ le_rfl)
  simpa only [Nat.cast_one, one_mul] using h

end FullModels

namespace MarkerClass

variable {α : Type} [Fintype α] (Ω : α → Type) [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
  (m : α → ℕ) (U : ∀ a, Subgroup (Equiv.Perm (Ω a)))

/-- The coordinates of the rest profile: `p` pairs and the exterior actions. -/
abbrev RestCoordinates (p : ℕ) :=
  OrbitProfileCoordinates (RepeatedMarkerMergedProfile.points Ω)
    (RepeatedMarkerMergedProfile.multiplicity m p) (RepeatedMarkerMergedProfile.action Ω U)

/-- The symmetries of the rest profile. -/
abbrev RestSymmetries (p : ℕ) :=
  orbitProfileSymmetries (RepeatedMarkerMergedProfile.points Ω)
    (RepeatedMarkerMergedProfile.multiplicity m p) (RepeatedMarkerMergedProfile.action Ω U)

/-- The coordinates of the complete profile. -/
abbrev SourceCoordinates (p g f : ℕ) :=
  OrbitProfileCoordinates (RepeatedMarkerCompleteProfile.points Ω)
    (RepeatedMarkerCompleteProfile.multiplicity m p g f) (RepeatedMarkerCompleteProfile.action Ω U)

/-- The symmetries of the complete profile. -/
abbrev SourceSymmetries (p g f : ℕ) :=
  orbitProfileSymmetries (RepeatedMarkerCompleteProfile.points Ω)
    (RepeatedMarkerCompleteProfile.multiplicity m p g f) (RepeatedMarkerCompleteProfile.action Ω U)

/-- Rest coordinates, extended by the identity on the fixed points and the markers. -/
def sourceExtension (p g f : ℕ) (c : RestCoordinates Ω m U p) : SourceCoordinates Ω m U p g f :=
  (fun i ↦ match i with
    | .inl _ => 1
    | .inr (.inl _) => 1
    | .inr (.inr b) => c.1 b,
   fun i ↦ match i with
    | .inl _ => fun _ ↦ 1
    | .inr (.inl _) => fun _ ↦ 1
    | .inr (.inr b) => c.2 b)

theorem sourceExtension_mul (p g f : ℕ) (c d : RestCoordinates Ω m U p) :
    sourceExtension Ω m U p g f (coordinateMul c d) =
      coordinateMul (sourceExtension Ω m U p g f c) (sourceExtension Ω m U p g f d) := by
  apply Prod.ext
  · funext i
    rcases i with _ | _ | b
    · exact (mul_one _).symm
    · exact (mul_one _).symm
    · rfl
  · funext i j
    rcases i with _ | _ | b
    · exact (mul_one _).symm
    · exact (mul_one _).symm
    · rfl

/-- The rest symmetries as symmetries of the complete profile. -/
def sourceHom (p g f : ℕ) : RestSymmetries Ω m U p →* SourceSymmetries Ω m U p g f :=
  symmetriesHom (sourceExtension Ω m U p g f) (sourceExtension_mul Ω m U p g f)

/-- A permutation of the last `p` of `q + p` positions. -/
def extendPerm (q : ℕ) {p : ℕ} (π : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (q + p)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin q)) π)).trans finSumFinEquiv

@[simp] theorem extendPerm_castAdd (q : ℕ) {p : ℕ} (π : Equiv.Perm (Fin p)) (i : Fin q) :
    extendPerm q π (Fin.castAdd p i) = Fin.castAdd p i := by
  simp [extendPerm]

@[simp] theorem extendPerm_natAdd (q : ℕ) {p : ℕ} (π : Equiv.Perm (Fin p)) (k : Fin p) :
    extendPerm q π (Fin.natAdd q k) = Fin.natAdd q (π k) := by
  simp [extendPerm]

@[simp] theorem extendPerm_symm_castAdd (q : ℕ) {p : ℕ} (π : Equiv.Perm (Fin p)) (i : Fin q) :
    (extendPerm q π).symm (Fin.castAdd p i) = Fin.castAdd p i := by
  rw [Equiv.symm_apply_eq, extendPerm_castAdd]

@[simp] theorem extendPerm_symm_natAdd (q : ℕ) {p : ℕ} (π : Equiv.Perm (Fin p)) (k : Fin p) :
    (extendPerm q π).symm (Fin.natAdd q k) = Fin.natAdd q (π.symm k) := by
  rw [Equiv.symm_apply_eq, extendPerm_natAdd, Equiv.apply_symm_apply]

theorem extendPerm_mul (q : ℕ) {p : ℕ} (π π' : Equiv.Perm (Fin p)) :
    extendPerm q (π * π') = extendPerm q π * extendPerm q π' := by
  apply Equiv.ext
  intro j
  induction j using Fin.addCases with
  | left i => simp [Equiv.Perm.mul_apply]
  | right k => simp [Equiv.Perm.mul_apply]

/-- The normalizer of the pair action. -/
abbrev PairNormalizer := Subgroup.normalizer
  ((criticalActionSubgroup .c2 : Subgroup (Equiv.Perm (criticalActionPoints .c2))) :
    Set (Equiv.Perm (criticalActionPoints .c2)))

/-- Normalizer coordinates of the merged pairs: the identity on the `q` new pairs. -/
def extendNormalizers (q : ℕ) {p : ℕ} (n : Fin p → PairNormalizer) :
    Fin (q + p) → PairNormalizer :=
  Fin.addCases (fun _ ↦ 1) n

@[simp] theorem extendNormalizers_castAdd (q : ℕ) {p : ℕ} (n : Fin p → PairNormalizer)
    (i : Fin q) : extendNormalizers q n (Fin.castAdd p i) = 1 := by
  simp [extendNormalizers]

@[simp] theorem extendNormalizers_natAdd (q : ℕ) {p : ℕ} (n : Fin p → PairNormalizer)
    (k : Fin p) : extendNormalizers q n (Fin.natAdd q k) = n k := by
  simp [extendNormalizers]

theorem extendNormalizers_mul (q : ℕ) {p : ℕ} (n n' : Fin p → PairNormalizer)
    (π : Equiv.Perm (Fin p)) (j : Fin (q + p)) :
    extendNormalizers q (fun k ↦ n (π k) * n' k) j =
      extendNormalizers q n (extendPerm q π j) * extendNormalizers q n' j := by
  induction j using Fin.addCases with
  | left i => simp
  | right k => simp

/-- Rest coordinates, extended by the identity on `q` new pairs placed before the old ones. -/
def mergedExtension (q p : ℕ) (c : RestCoordinates Ω m U p) : RestCoordinates Ω m U (q + p) :=
  (fun i ↦ match i with
    | .inl u => extendPerm q (p := p) (c.1 (.inl u))
    | .inr a => c.1 (.inr a),
   fun i ↦ match i with
    | .inl u => extendNormalizers q (p := p) (c.2 (.inl u))
    | .inr a => c.2 (.inr a))

theorem mergedExtension_mul (q p : ℕ) (c d : RestCoordinates Ω m U p) :
    mergedExtension Ω m U q p (coordinateMul c d) =
      coordinateMul (mergedExtension Ω m U q p c) (mergedExtension Ω m U q p d) := by
  apply Prod.ext
  · funext i
    rcases i with u | a
    · exact extendPerm_mul q _ _
    · rfl
  · funext i j
    rcases i with u | a
    · exact extendNormalizers_mul q (c.2 (.inl u)) (d.2 (.inl u)) (d.1 (.inl u)) j
    · rfl

theorem mergedExtension_injective (q p : ℕ) :
    Function.Injective (mergedExtension Ω m U q p) := by
  intro c d h
  apply Prod.ext
  · funext i
    rcases i with u | a
    · have h1 : extendPerm q (c.1 (.inl u)) = extendPerm q (d.1 (.inl u)) :=
        congrFun (congrArg Prod.fst h) (.inl u)
      apply Equiv.ext
      intro k
      have h2 := Equiv.congr_fun h1 (Fin.natAdd q k)
      rw [extendPerm_natAdd, extendPerm_natAdd] at h2
      exact (Fin.natAdd_inj q).mp h2
    · exact congrFun (congrArg Prod.fst h) (.inr a)
  · funext i k
    rcases i with u | a
    · have h1 : extendNormalizers q (c.2 (.inl u)) = extendNormalizers q (d.2 (.inl u)) :=
        congrFun (congrArg Prod.snd h) (.inl u)
      have h2 := congrFun h1 (Fin.natAdd q k)
      rwa [extendNormalizers_natAdd, extendNormalizers_natAdd] at h2
    · exact congrFun (congrFun (congrArg Prod.snd h) (.inr a)) k

/-- The rest symmetries as symmetries of the merged profile. -/
def mergedHom (q p : ℕ) : RestSymmetries Ω m U p →* RestSymmetries Ω m U (q + p) :=
  symmetriesHom (mergedExtension Ω m U q p) (mergedExtension_mul Ω m U q p)

theorem mergedHom_injective (q p : ℕ) : Function.Injective (mergedHom Ω m U q p) :=
  symmetriesHom_injective _ _ (mergedExtension_injective Ω m U q p)

theorem exteriorDenominator_pos :
    (0 : ℚ) < RepeatedMarkerMergedProfile.exteriorDenominator Ω m U :=
  Finset.prod_pos fun a _ ↦
    mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem card_restSymmetries (p : ℕ) :
    (Nat.card (RestSymmetries Ω m U p) : ℝ) =
      (2 : ℝ) ^ p * p.factorial * (RepeatedMarkerMergedProfile.exteriorDenominator Ω m U : ℝ) := by
  have h := orbitProfileSymmetries_card (RepeatedMarkerMergedProfile.points Ω)
    (RepeatedMarkerMergedProfile.multiplicity m p) (RepeatedMarkerMergedProfile.action Ω U)
  have d := congrArg (fun x : ℚ ↦ (x : ℝ)) (RepeatedMarkerMergedProfile.denominator Ω m U p)
  push_cast at d
  rw [h]
  push_cast
  exact d

/-- The merged symmetries have `2^q (q+p)!/p!` times as many elements as the rest symmetries. -/
theorem card_mergedSymmetries_div (q p : ℕ) :
    (Nat.card (RestSymmetries Ω m U (q + p)) : ℝ) / Nat.card (RestSymmetries Ω m U p) =
      (2 : ℝ) ^ q * ((q + p).factorial : ℝ) / p.factorial := by
  rw [card_restSymmetries, card_restSymmetries]
  have hE : (RepeatedMarkerMergedProfile.exteriorDenominator Ω m U : ℝ) ≠ 0 := by
    exact_mod_cast (exteriorDenominator_pos Ω m U).ne'
  have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  rw [pow_add]
  field_simp

/-- The rest symmetries acting on the full models of the complete profile. -/
abbrev sourceAction (p g f : ℕ) := fullModelAction (sourceHom Ω m U p g f)

/-- The rest symmetries acting on the full models of the merged profile. -/
abbrev mergedAction (q p : ℕ) := fullModelAction (mergedHom Ω m U q p)

/-- The full models of the merged profile with `q` new pairs. -/
abbrev MergedModels (q p : ℕ) :=
  {K // OrbitProfileFull (m := RepeatedMarkerMergedProfile.multiplicity m (q + p))
    (RepeatedMarkerMergedProfile.action Ω U) 1 K}

/-- An orbit sum of the rest symmetries on the merged models is at most `2^q (q+p)!/p!` times the
orbit sum of all the merged symmetries. -/
theorem orbitSum_merged_le (q p : ℕ) {w : MergedModels Ω m U q p → ℝ} (hw : ∀ K, 0 ≤ w K) :
    @orbitSum (RestSymmetries Ω m U p) _ _ (mergedAction Ω m U q p) w ≤
      (2 : ℝ) ^ q * ((q + p).factorial : ℝ) / p.factorial *
        @orbitSum (RestSymmetries Ω m U (q + p)) _ _
          (orbitProfileSymmetriesAction (orbitProfileFull_family_natural _ _)) w := by
  have h := orbitSum_fullModel_le_index (mergedHom Ω m U q p) (mergedHom_injective Ω m U q p) hw
  rwa [card_mergedSymmetries_div] at h

end MarkerClass

end SymmetricSubgroupAsymptotics

end
