module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.OrbitSums
public import SymmetricSubgroupAsymptotics.GroupTheory.JointSourceGraphs

@[expose] public section

/-!
# Class source moments

The class form of the source moments. A permutation `σ` of `Z` acts on subgroups `K` of
`G × Sym(Z)` by conjugating the second coordinate (`coordinateAction`), and on subgroups of
`Sym(Z)` by relabelling (`relabelAction`). The projection `K ↦ K.map snd` to the source subgroup
commutes with both. For a source `J ≤ Sym(Z)`, `sourceOrbitCount G J` is the number of orbits of
the normalizer of `J` on the subgroups of `G × Sym(Z)` with source `J`. It is at least the number
of orbits of `N(J)` on the maps `J → G`, since each map has its graph there.

The class moment of these counts is bounded by a class moment in a larger degree
(`classSourceMoment_le`):
`∑_J |N(J)| |J|^s / b! · sourceOrbitCount Q J ^ q ≤ (b+qu)!/b! · classMoment s (b+qu)`,
when `Q` is a quotient of a group acting faithfully on `u` points. The `q`-th power is at most
the count for `Q^q` (`sourceOrbitCount_pow_le`), the fibration over the source turns the
moment into one orbit sum (`sum_classTerm_sourceOrbitCount_le`), and the pullback graph is a
relabelling-equivariant injection into the subgroups of `S_{b+qu}`
(`coordinateOrbitSum_le_classMoment`). This is the class form of `jointSourceHom_orderMoment_le`,
with the same factor `(b+qu)!/b!` after the normalization by `n!`.

A per-source labelled bound also transfers: `|N(J)| ≤ b!` gives
`∑_J |N(J)| |J|^s / b! · f(J) ≤ ∑_J |J|^s f(J)` (`sum_classTerm_le_sum`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics

open MulAction OrderMoments

theorem finite_subgroup {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

/-! ### The two actions -/

/-- Relabelling, as an action on all subgroups. -/
def relabelAction (X : Type*) : MulAction (Equiv.Perm X) (Subgroup (Equiv.Perm X)) where
  smul σ H := relabelSubgroup σ H
  one_smul H := relabelSubgroup_one H
  mul_smul σ τ H := (relabelSubgroup_mul σ τ H).symm

section Coordinates

variable (G : Type*) [Group G] (Z : Type*)

/-- Conjugation of the second coordinate. -/
def coordinateChange (σ : Equiv.Perm Z) : G × Equiv.Perm Z ≃* G × Equiv.Perm Z :=
  (MulEquiv.refl G).prodCongr (MulAut.conj σ)

theorem coordinateChange_apply (σ : Equiv.Perm Z) (x : G × Equiv.Perm Z) :
    coordinateChange G Z σ x = (x.1, σ * x.2 * σ⁻¹) := rfl

theorem coordinateChange_symm_apply (σ : Equiv.Perm Z) (x : G × Equiv.Perm Z) :
    (coordinateChange G Z σ).symm x = (x.1, σ⁻¹ * x.2 * σ) := rfl

/-- A permutation of `Z` acts on the subgroups of `G × Sym(Z)` by conjugating the second
coordinate. -/
def coordinateAction : MulAction (Equiv.Perm Z) (Subgroup (G × Equiv.Perm Z)) where
  smul σ K := K.map (coordinateChange G Z σ).toMonoidHom
  one_smul K := by
    change K.map (coordinateChange G Z 1).toMonoidHom = K
    have h : (coordinateChange G Z 1).toMonoidHom = MonoidHom.id _ :=
      MonoidHom.ext fun x ↦ Prod.ext rfl (by simp [coordinateChange_apply])
    rw [h, Subgroup.map_id]
  mul_smul σ τ K := by
    change K.map (coordinateChange G Z (σ * τ)).toMonoidHom =
      (K.map (coordinateChange G Z τ).toMonoidHom).map (coordinateChange G Z σ).toMonoidHom
    rw [Subgroup.map_map]
    rfl

/-- The source of a subgroup of `G × Sym(Z)`: its projection to `Sym(Z)`. -/
def sourceMap (K : Subgroup (G × Equiv.Perm Z)) : Subgroup (Equiv.Perm Z) :=
  K.map (MonoidHom.snd G (Equiv.Perm Z))

attribute [local instance] relabelAction coordinateAction

theorem coordinateAction_smul (σ : Equiv.Perm Z) (K : Subgroup (G × Equiv.Perm Z)) :
    σ • K = K.map (coordinateChange G Z σ).toMonoidHom := rfl

theorem relabelAction_smul {X : Type*} (σ : Equiv.Perm X) (H : Subgroup (Equiv.Perm X)) :
    σ • H = relabelSubgroup σ H := rfl

theorem mem_coordinateAction_smul (σ : Equiv.Perm Z) (K : Subgroup (G × Equiv.Perm Z))
    (x : G × Equiv.Perm Z) : x ∈ σ • K ↔ (x.1, σ⁻¹ * x.2 * σ) ∈ K := by
  rw [coordinateAction_smul, Subgroup.mem_map_equiv, coordinateChange_symm_apply]

/-- The source commutes with the two actions. -/
theorem sourceMap_smul (σ : Equiv.Perm Z) (K : Subgroup (G × Equiv.Perm Z)) :
    sourceMap G Z (σ • K) = σ • sourceMap G Z K := by
  change (K.map (coordinateChange G Z σ).toMonoidHom).map (MonoidHom.snd G (Equiv.Perm Z)) =
    (K.map (MonoidHom.snd G (Equiv.Perm Z))).map σ.permCongrHom.toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl

theorem card_stabilizer_relabel {X : Type*} (H : Subgroup (Equiv.Perm X)) :
    Nat.card (stabilizer (Equiv.Perm X) H) =
      Nat.card (Subgroup.normalizer (H : Set (Equiv.Perm X))) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦
    mem_stabilizer_iff.trans (mem_normalizer_iff_relabel σ H).symm)

/-- The class moment is the orbit sum of `|H|^s` for relabelling. -/
theorem classMoment_eq_orbitSum (s n : ℕ) :
    classMoment s n = orbitSum (Equiv.Perm (Fin n))
      (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ (Nat.card H : ℝ) ^ s) := by
  classical
  haveI := finite_subgroup_perm (X := Fin n)
  letI : Fintype (Subgroup (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  unfold classMoment classTerm orbitSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_div]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [card_stabilizer_relabel]

/-- The number of orbits of the normalizer of `J` on the subgroups of `G × Sym(Z)` with
source `J`. -/
def sourceOrbitCount (J : Subgroup (Equiv.Perm Z)) : ℝ :=
  @orbitSum (stabilizer (Equiv.Perm Z) J) {K : Subgroup (G × Equiv.Perm Z) // sourceMap G Z K = J}
    _ (fibreAction (sourceMap G Z) (sourceMap_smul G Z) J) (fun _ ↦ 1)

theorem sourceOrbitCount_nonneg (J : Subgroup (Equiv.Perm Z)) : 0 ≤ sourceOrbitCount G Z J :=
  @orbitSum_nonneg _ _ _ (fibreAction (sourceMap G Z) (sourceMap_smul G Z) J) _
    fun _ ↦ zero_le_one

end Coordinates

attribute [local instance] relabelAction coordinateAction

/-! ### Orbit sums -/

theorem orbitSum_const_mul {A Y : Type*} [Group A] [MulAction A Y] [Finite Y] (c : ℝ)
    (w : Y → ℝ) : orbitSum A (fun y ↦ c * w y) = c * orbitSum A w := by
  letI := Fintype.ofFinite Y
  unfold orbitSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- An injective equivariant map along an injective homomorphism. -/
theorem orbitSum_le_of_injective_equivariant {A Y A' Y' : Type*} [Group A] [MulAction A Y]
    [Group A'] [MulAction A' Y'] [Finite A] [Finite A'] [Finite Y] [Finite Y']
    (ι : A →* A') (hι : Function.Injective ι) (f : Y → Y') (hfi : Function.Injective f)
    (hf : ∀ (a : A) y, f (a • y) = ι a • f y) {w : Y → ℝ} {w' : Y' → ℝ}
    (hw' : ∀ y', 0 ≤ w' y') (hle : ∀ y, w y ≤ w' (f y)) :
    orbitSum A w ≤ Nat.card A' / Nat.card A * orbitSum A' w' := by
  have h := orbitSum_le_of_equivariant ι hι f hf 1 (fun y' ↦ by
    haveI : Subsingleton {y // f y = y'} :=
      ⟨fun a b ↦ Subtype.ext (hfi (a.2.trans b.2.symm))⟩
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance) hw' hle
  simpa using h

/-! ### The fibration over the source -/

theorem card_map_snd_le {G : Type*} [Group G] [Finite G] {Z : Type*} [Finite Z]
    (K : Subgroup (G × Equiv.Perm Z)) : Nat.card (sourceMap G Z K) ≤ Nat.card K :=
  Nat.card_le_card_of_surjective _ ((MonoidHom.snd G (Equiv.Perm Z)).subgroupMap_surjective K)

/-- The fibration over the source: the class moment of the source orbit counts is at most the
orbit sum of `|K|^s`. -/
theorem sum_classTerm_sourceOrbitCount_le (G : Type*) [Group G] [Finite G] (Z : Type*)
    [Finite Z] (s : ℕ) :
    ∑ᶠ J : Subgroup (Equiv.Perm Z), classTerm s J * sourceOrbitCount G Z J ≤
      orbitSum (Equiv.Perm Z) (fun K : Subgroup (G × Equiv.Perm Z) ↦ (Nat.card K : ℝ) ^ s) := by
  classical
  haveI := finite_subgroup (G := G × Equiv.Perm Z)
  haveI := finite_subgroup (G := Equiv.Perm Z)
  letI : Fintype (Subgroup (Equiv.Perm Z)) := Fintype.ofFinite _
  rw [orbitSum_fibration (sourceMap G Z) (sourceMap_smul G Z), finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  letI := fibreAction (sourceMap G Z) (sourceMap_smul G Z) J
  have hfib : (Nat.card J : ℝ) ^ s * sourceOrbitCount G Z J ≤
      orbitSum (stabilizer (Equiv.Perm Z) J)
        (fun K : {K : Subgroup (G × Equiv.Perm Z) // sourceMap G Z K = J} ↦
          (Nat.card K.1 : ℝ) ^ s) := by
    unfold sourceOrbitCount
    rw [← orbitSum_const_mul]
    refine orbitSum_mono fun K ↦ ?_
    rw [mul_one]
    have h := card_map_snd_le K.1
    rw [K.2] at h
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) s
  unfold classTerm
  rw [card_stabilizer_relabel] at *
  calc
    (Nat.card (Subgroup.normalizer (J : Set (Equiv.Perm Z))) : ℝ) * (Nat.card J : ℝ) ^ s /
        Nat.card (Equiv.Perm Z) * sourceOrbitCount G Z J =
        (Nat.card (Subgroup.normalizer (J : Set (Equiv.Perm Z))) : ℝ) /
          Nat.card (Equiv.Perm Z) * ((Nat.card J : ℝ) ^ s * sourceOrbitCount G Z J) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfib (by positivity)

/-! ### The pullback graph -/

/-- The pullback graph into a larger symmetric group commutes with relabelling, so the orbit sum
of `|K|^s` over the subgroups of `Q × S_b` is at most `m!/b!` times the class moment of `S_m`. -/
theorem coordinateOrbitSum_le_classMoment {A Q : Type*} [Group A] [Group Q] [Finite A]
    (π : A →* Q) (hπ : Function.Surjective π) {b m : ℕ}
    (φ : A × Equiv.Perm (Fin b) →* Equiv.Perm (Fin m)) (hφ : Function.Injective φ) (s : ℕ) :
    orbitSum (Equiv.Perm (Fin b))
        (fun K : Subgroup (Q × Equiv.Perm (Fin b)) ↦ (Nat.card K : ℝ) ^ s) ≤
      m.factorial / b.factorial * classMoment s m := by
  haveI : Finite Q := Finite.of_surjective π hπ
  haveI := finite_subgroup (G := Q × Equiv.Perm (Fin b))
  haveI := finite_subgroup (G := Equiv.Perm (Fin m))
  let π' : A × Equiv.Perm (Fin b) →* Q × Equiv.Perm (Fin b) :=
    π.prodMap (MonoidHom.id _)
  have hπ' : Function.Surjective π' := by
    rintro ⟨x, y⟩
    obtain ⟨a, ha⟩ := hπ x
    exact ⟨(a, y), Prod.ext ha rfl⟩
  let ι : Equiv.Perm (Fin b) →* Equiv.Perm (Fin m) := φ.comp (MonoidHom.inr A _)
  have hι : Function.Injective ι := hφ.comp fun x y h ↦ congrArg Prod.snd h
  let f : Subgroup (Q × Equiv.Perm (Fin b)) → Subgroup (Equiv.Perm (Fin m)) :=
    fun K ↦ (K.comap π').map φ
  have hfi : Function.Injective f :=
    (Subgroup.map_injective hφ).comp (Subgroup.comap_injective hπ')
  have hcomap : ∀ (σ : Equiv.Perm (Fin b)) (K : Subgroup (Q × Equiv.Perm (Fin b))),
      (σ • K).comap π' = (K.comap π').map (coordinateChange A (Fin b) σ).toMonoidHom := by
    intro σ K
    ext x
    rw [Subgroup.mem_comap, mem_coordinateAction_smul, Subgroup.mem_map_equiv,
      Subgroup.mem_comap, coordinateChange_symm_apply]
    rfl
  have hf : ∀ (σ : Equiv.Perm (Fin b)) K, f (σ • K) = ι σ • f K := by
    intro σ K
    change ((σ • K).comap π').map φ = ((K.comap π').map φ).map (ι σ).permCongrHom.toMonoidHom
    rw [hcomap, Subgroup.map_map, Subgroup.map_map]
    congr 1
    refine MonoidHom.ext fun x ↦ ?_
    have hx : coordinateChange A (Fin b) σ x = (1, σ) * x * (1, σ)⁻¹ := by
      rw [coordinateChange_apply]
      ext <;> simp
    have hp : ∀ p : Equiv.Perm (Fin m), (ι σ).permCongr p = ι σ * p * (ι σ)⁻¹ := by
      intro p
      ext z
      simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    show φ (coordinateChange A (Fin b) σ x) = (ι σ).permCongr (φ x)
    rw [hp, hx, map_mul, map_mul, map_inv]
    rfl
  have hle : ∀ K : Subgroup (Q × Equiv.Perm (Fin b)),
      (Nat.card K : ℝ) ^ s ≤ (Nat.card (f K) : ℝ) ^ s := by
    intro K
    have h1 : Nat.card (f K) = Nat.card (K.comap π') := Subgroup.card_map_of_injective hφ
    have h2 : Nat.card K ≤ Nat.card (K.comap π') := by
      have hs := Nat.card_le_card_of_surjective _ (π'.subgroupMap_surjective (K.comap π'))
      rwa [Subgroup.map_comap_eq_self_of_surjective hπ'] at hs
    rw [h1]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h2) s
  have h := orbitSum_le_of_injective_equivariant ι hι f hfi hf
    (w := fun K : Subgroup (Q × Equiv.Perm (Fin b)) ↦ (Nat.card K : ℝ) ^ s)
    (w' := fun L : Subgroup (Equiv.Perm (Fin m)) ↦ (Nat.card L : ℝ) ^ s)
    (fun _ ↦ by positivity) hle
  rw [classMoment_eq_orbitSum]
  simpa [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] using h

/-! ### Powers -/

/-- The subgroup of `G^q × Sym(Z)` of the points whose every coordinate lies in the given
subgroup over the same source. -/
def jointCoordinateSubgroup {G Z : Type*} [Group G] {q : ℕ}
    (Ks : Fin q → Subgroup (G × Equiv.Perm Z)) (J : Subgroup (Equiv.Perm Z)) :
    Subgroup ((Fin q → G) × Equiv.Perm Z) where
  carrier := {x | x.2 ∈ J ∧ ∀ i, (x.1 i, x.2) ∈ Ks i}
  one_mem' := ⟨J.one_mem, fun i ↦ (Ks i).one_mem⟩
  mul_mem' := by
    rintro x y ⟨hx, hxi⟩ ⟨hy, hyi⟩
    exact ⟨J.mul_mem hx hy, fun i ↦ (Ks i).mul_mem (hxi i) (hyi i)⟩
  inv_mem' := by
    rintro x ⟨hx, hxi⟩
    exact ⟨J.inv_mem hx, fun i ↦ (Ks i).inv_mem (hxi i)⟩

section Powers

variable {G Z : Type*} [Group G] {q : ℕ}

theorem exists_mem_of_sourceMap {K : Subgroup (G × Equiv.Perm Z)} {J : Subgroup (Equiv.Perm Z)}
    (hK : sourceMap G Z K = J) {z : Equiv.Perm Z} (hz : z ∈ J) : ∃ g : G, (g, z) ∈ K := by
  rw [← hK] at hz
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hz
  exact ⟨x.1, hx⟩

theorem sourceMap_jointCoordinateSubgroup (J : Subgroup (Equiv.Perm Z))
    (Ks : Fin q → Subgroup (G × Equiv.Perm Z)) (hKs : ∀ i, sourceMap G Z (Ks i) = J) :
    sourceMap (Fin q → G) Z (jointCoordinateSubgroup Ks J) = J := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.1
  · intro hz
    choose g hg using fun i ↦ exists_mem_of_sourceMap (hKs i) hz
    exact ⟨(g, z), ⟨hz, hg⟩, rfl⟩

theorem jointCoordinateSubgroup_proj (J : Subgroup (Equiv.Perm Z))
    (Ks : Fin q → Subgroup (G × Equiv.Perm Z)) (hKs : ∀ i, sourceMap G Z (Ks i) = J) (i : Fin q) :
    (jointCoordinateSubgroup Ks J).map
      ((Pi.evalMonoidHom (fun _ : Fin q ↦ G) i).prodMap (MonoidHom.id _)) = Ks i := by
  classical
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.2 i
  · intro hy
    have hz : y.2 ∈ J := by
      rw [← hKs i]
      exact ⟨y, hy, rfl⟩
    choose g hg using fun j ↦ exists_mem_of_sourceMap (hKs j) hz
    refine ⟨(Function.update g i y.1, y.2), ⟨hz, fun j ↦ ?_⟩, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa using hy
      · simpa [Function.update_of_ne hj] using hg j
    · simp

theorem mem_relabel_iff_of_stabilizer {J : Subgroup (Equiv.Perm Z)} {σ : Equiv.Perm Z}
    (hσ : σ ∈ stabilizer (Equiv.Perm Z) J) (z : Equiv.Perm Z) : σ⁻¹ * z * σ ∈ J ↔ z ∈ J := by
  have h : relabelSubgroup σ J = J := mem_stabilizer_iff.mp hσ
  conv_rhs => rw [← h]
  rw [mem_relabelSubgroup, permCongr_symm_eq_conj]

/-- The `q`-th power of the source orbit count is at most the source orbit count of `G^q`. -/
theorem sourceOrbitCount_pow_le [Finite G] [Finite Z] (J : Subgroup (Equiv.Perm Z)) (q : ℕ) :
    sourceOrbitCount G Z J ^ q ≤ sourceOrbitCount (Fin q → G) Z J := by
  classical
  haveI := finite_subgroup (G := G × Equiv.Perm Z)
  haveI := finite_subgroup (G := (Fin q → G) × Equiv.Perm Z)
  let F₁ := {K : Subgroup (G × Equiv.Perm Z) // sourceMap G Z K = J}
  let F := {K : Subgroup ((Fin q → G) × Equiv.Perm Z) // sourceMap (Fin q → G) Z K = J}
  letI : MulAction (stabilizer (Equiv.Perm Z) J) F₁ :=
    fibreAction (sourceMap G Z) (sourceMap_smul G Z) J
  letI : MulAction (stabilizer (Equiv.Perm Z) J) F :=
    fibreAction (sourceMap (Fin q → G) Z) (sourceMap_smul (Fin q → G) Z) J
  let f : (Fin q → F₁) → F := fun Ks ↦
    ⟨jointCoordinateSubgroup (fun i ↦ (Ks i).1) J,
      sourceMap_jointCoordinateSubgroup J _ fun i ↦ (Ks i).2⟩
  have hfi : Function.Injective f := by
    intro Ks Ks' h
    funext i
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    rw [← jointCoordinateSubgroup_proj J (fun i ↦ (Ks i).1) (fun i ↦ (Ks i).2) i,
      ← jointCoordinateSubgroup_proj J (fun i ↦ (Ks' i).1) (fun i ↦ (Ks' i).2) i]
    exact congrArg _ h'
  have hf : ∀ (a : stabilizer (Equiv.Perm Z) J) Ks, f (a • Ks) = MonoidHom.id _ a • f Ks := by
    intro a Ks
    apply Subtype.ext
    change jointCoordinateSubgroup (fun i ↦ a.1 • (Ks i).1) J =
      a.1 • jointCoordinateSubgroup (fun i ↦ (Ks i).1) J
    ext x
    rw [mem_coordinateAction_smul]
    change (x.2 ∈ J ∧ ∀ i, (x.1 i, x.2) ∈ a.1 • (Ks i).1) ↔
      (a.1⁻¹ * x.2 * a.1 ∈ J ∧ ∀ i, (x.1 i, a.1⁻¹ * x.2 * a.1) ∈ (Ks i).1)
    simp only [mem_coordinateAction_smul, mem_relabel_iff_of_stabilizer a.2]
  have h1 := card_orbits_pow_le (A := stabilizer (Equiv.Perm Z) J) (Y := F₁) q
  have h2 := orbitSum_le_of_injective_equivariant (MonoidHom.id _) Function.injective_id f hfi hf
    (w := fun _ ↦ (1 : ℝ)) (w' := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  have hpos : (0 : ℝ) < Nat.card (stabilizer (Equiv.Perm Z) J) := by exact_mod_cast Nat.card_pos
  rw [div_self hpos.ne', one_mul, orbitSum_one, orbitSum_one] at h2
  unfold sourceOrbitCount
  change orbitSum (stabilizer (Equiv.Perm Z) J) (fun _ : F₁ ↦ (1 : ℝ)) ^ q ≤
    orbitSum (stabilizer (Equiv.Perm Z) J) (fun _ : F ↦ (1 : ℝ))
  rw [orbitSum_one, orbitSum_one]
  calc
    (Nat.card (orbitRel.Quotient (stabilizer (Equiv.Perm Z) J) F₁) : ℝ) ^ q ≤
        Nat.card (orbitRel.Quotient (stabilizer (Equiv.Perm Z) J) (Fin q → F₁)) := by
      exact_mod_cast h1
    _ ≤ _ := h2

end Powers

/-! ### The class source moment -/

/-- The class form of `jointSourceHom_orderMoment_le`: with `Q` a quotient of a group acting
faithfully on `u` points, the class moment of the `q`-th powers of the source orbit counts is at
most `(b+qu)!/b!` times the class moment of `S_{b+qu}`. -/
theorem classSourceMoment_le {A Q : Type*} [Group A] [Group Q] (π : A →* Q)
    (hπ : Function.Surjective π) {u : ℕ} (ρ : A →* Equiv.Perm (Fin u))
    (hρ : Function.Injective ρ) (s b q : ℕ) :
    ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J * sourceOrbitCount Q (Fin b) J ^ q ≤
      (b + q * u).factorial / b.factorial * classMoment s (b + q * u) := by
  haveI : Finite A := Finite.of_injective ρ hρ
  haveI : Finite Q := Finite.of_surjective π hπ
  haveI := finite_subgroup (G := Equiv.Perm (Fin b))
  let πq : (Fin q → A) →* (Fin q → Q) := π.compLeft (Fin q)
  have hπq : Function.Surjective πq := by
    intro y
    choose x hx using fun i ↦ hπ (y i)
    exact ⟨x, funext hx⟩
  calc
    _ ≤ ∑ᶠ J : Subgroup (Equiv.Perm (Fin b)),
        classTerm s J * sourceOrbitCount (Fin q → Q) (Fin b) J :=
      finsum_le_finsum_of_le fun J ↦ mul_le_mul_of_nonneg_left
        (sourceOrbitCount_pow_le J q) (classTerm_nonneg s J)
    _ ≤ _ := sum_classTerm_sourceOrbitCount_le (Fin q → Q) (Fin b) s
    _ ≤ _ := coordinateOrbitSum_le_classMoment πq hπq (jointDisjointFiniteAction ρ b q)
      (jointDisjointFiniteAction_injective ρ hρ b q) s

/-- A labelled per-source bound transfers to class weights, since `|N(J)| ≤ b!`. -/
theorem sum_classTerm_le_sum {X : Type*} [Finite X] (s : ℕ) (f : Subgroup (Equiv.Perm X) → ℝ)
    (hf : ∀ J, 0 ≤ f J) :
    ∑ᶠ J : Subgroup (Equiv.Perm X), classTerm s J * f J ≤
      ∑ᶠ J : Subgroup (Equiv.Perm X), (Nat.card J : ℝ) ^ s * f J := by
  haveI := finite_subgroup_perm (X := X)
  refine finsum_le_finsum_of_le fun J ↦ mul_le_mul_of_nonneg_right ?_ (hf J)
  unfold classTerm
  have hA : (0 : ℝ) < Nat.card (Equiv.Perm X) := by exact_mod_cast Nat.card_pos
  have hN : (Nat.card (Subgroup.normalizer (J : Set (Equiv.Perm X))) : ℝ) ≤
      Nat.card (Equiv.Perm X) := by exact_mod_cast Subgroup.card_le_card_group _
  rw [div_le_iff₀ hA]
  calc
    (Nat.card (Subgroup.normalizer (J : Set (Equiv.Perm X))) : ℝ) * (Nat.card J : ℝ) ^ s ≤
        Nat.card (Equiv.Perm X) * (Nat.card J : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by ring

end SymmetricSubgroupAsymptotics

end
