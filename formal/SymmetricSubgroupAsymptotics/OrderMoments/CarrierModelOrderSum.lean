module

public import SymmetricSubgroupAsymptotics.OrderMoments.BinaryDualCount
public import SymmetricSubgroupAsymptotics.OrderMoments.CriticalModelOrderSum
public import SymmetricSubgroupAsymptotics.OrderMoments.MarkerPhysicalOrderSum
public import SymmetricSubgroupAsymptotics.GroupTheory.OddCriticalProfiles
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierMixedProfile

@[expose] public section

/-!
# Mixed model subgroups weighted by their order

Let `p` be a critical profile and `m` a multiplicity of carrier actions. A model subgroup `H`
of the mixed product has a binary image `V` in `𝔽₂^R`, `R = rank p`, under the critical
quotient, whose kernel has order `κ = 2^t |carriers|` with `t = d8 + e8`. So `|H| ≤ κ |V|`,
and `H` has at least `|V|` homomorphisms to `C_2` (`card_range_le_card_hom`). The graph of a
nontrivial homomorphism `H → C_2` is a model subgroup of the same order for the profile with
one more `C_2` block, and the graph determines `H` and the homomorphism. So
`∑ |H|^{s+1} ≤ κ (∑_p |H|^s + ∑_{p + C_2} |H|^s)` (`orderSum_succ_le`), and by induction the
weighted count of `p` is at most `(2κ)^s` times the largest count of the profiles with at most
`s` more `C_2` blocks (`modelFamily_orderSum_le`). The rank of those profiles is at most
`R + s`, which is how the weight enters the existing model counts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics.OrderMoments.CarrierModelOrderSum

open BinaryCarrierMixedProfile

local instance subgroupFinite {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

theorem finsum_const_real {A : Type*} [Finite A] (c : ℝ) :
    ∑ᶠ _ : A, c = Nat.card A * c := by
  letI := Fintype.ofFinite A
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

theorem finsum_mul_add {A : Type*} [Finite A] (c : ℝ) (f g : A → ℝ) :
    ∑ᶠ a, c * (f a + g a) = c * (∑ᶠ a, f a + ∑ᶠ a, g a) := by
  letI := Fintype.ofFinite A
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_add_distrib, Finset.mul_sum]

/-- The carrier blocks of the mixed product. -/
abbrev RestProduct {ι : Type} {Ω : ι → Type} (U : ∀ i, Subgroup (Equiv.Perm (Ω i)))
    (m : ι → ℕ) :=
  OrbitProfileProductGroup m U

/-! ### Splitting the mixed product -/

section Split

variable {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) (m : ι → ℕ)

/-- The critical blocks. -/
def critPart (p : CriticalProfile) : OriginalProduct Ω U p m →* CriticalOriginalProduct p where
  toFun g k := g (.inl k)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The carrier blocks. -/
def restPart (p : CriticalProfile) : OriginalProduct Ω U p m →* RestProduct U m where
  toFun g t := g (.inr t)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The mixed product is the product of its critical and carrier blocks. -/
def assemble (p : CriticalProfile) :
    CriticalOriginalProduct p × RestProduct U m ≃* OriginalProduct Ω U p m where
  toFun g i := match i with
    | .inl k => g.1 k
    | .inr t => g.2 t
  invFun g := (critPart Ω U m p g, restPart Ω U m p g)
  left_inv _ := rfl
  right_inv g := by
    funext i
    cases i <;> rfl
  map_mul' g h := by
    funext i
    cases i <;> rfl

@[simp] theorem critPart_assemble (p : CriticalProfile)
    (g : CriticalOriginalProduct p × RestProduct U m) :
    critPart Ω U m p (assemble Ω U m p g) = g.1 := rfl

@[simp] theorem restPart_assemble (p : CriticalProfile)
    (g : CriticalOriginalProduct p × RestProduct U m) :
    restPart Ω U m p (assemble Ω U m p g) = g.2 := rfl

theorem assemble_parts (p : CriticalProfile) (g : OriginalProduct Ω U p m) :
    assemble Ω U m p (critPart Ω U m p g, restPart Ω U m p g) = g :=
  (assemble Ω U m p).apply_symm_apply g

theorem eq_of_parts (p : CriticalProfile) {g h : OriginalProduct Ω U p m}
    (hc : critPart Ω U m p g = critPart Ω U m p h)
    (hr : restPart Ω U m p g = restPart Ω U m p h) : g = h := by
  rw [← assemble_parts Ω U m p g, ← assemble_parts Ω U m p h, hc, hr]

/-- Fullness of a mixed subgroup is fullness of its critical and carrier images. -/
theorem full_iff_parts (p : CriticalProfile) (H : Subgroup (OriginalProduct Ω U p m)) :
    OrbitProfileProductFull (multiplicity p m) (action Ω U) H ↔
      OrbitProfileProductFull p.multiplicity criticalActionSubgroup
          (H.map (critPart Ω U m p)) ∧
        OrbitProfileProductFull m U (H.map (restPart Ω U m p)) := by
  constructor
  · intro h
    constructor
    · intro k j u
      obtain ⟨g, hg⟩ := h (.inl k) j u
      exact ⟨⟨critPart Ω U m p g.1, Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩⟩, hg⟩
    · intro t j u
      obtain ⟨g, hg⟩ := h (.inr t) j u
      exact ⟨⟨restPart Ω U m p g.1, Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩⟩, hg⟩
  · rintro ⟨hc, hr⟩ i j u
    cases i with
    | inl k =>
      obtain ⟨g, hg⟩ := hc k j u
      obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp g.2
      refine ⟨⟨a, ha⟩, ?_⟩
      change critPart Ω U m p a k j = u
      rw [he]
      exact hg
    | inr t =>
      obtain ⟨g, hg⟩ := hr t j u
      obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp g.2
      refine ⟨⟨a, ha⟩, ?_⟩
      change restPart Ω U m p a t j = u
      rw [he]
      exact hg

end Split

/-! ### The critical quotient and its kernel -/

section Quotient

variable {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) (m : ι → ℕ)

/-- The critical quotient of the mixed product. -/
def quotient (p : CriticalProfile) :
    OriginalProduct Ω U p m →* Multiplicative (Fin p.rank → ZMod 2) :=
  (criticalOccurrenceProductQuotient p).comp
    ((criticalProfileOccurrenceEquiv p).toMonoidHom.comp (critPart Ω U m p))

theorem card_quotient_ker_le (p : CriticalProfile) :
    Nat.card (quotient Ω U m p).ker ≤ 2 ^ p.kernelRank * Nat.card (RestProduct U m) := by
  let f : (quotient Ω U m p).ker → (criticalOccurrenceProductQuotient p).ker × RestProduct U m :=
    fun g => (⟨criticalProfileOccurrenceEquiv p (critPart Ω U m p g.1), g.2⟩,
      restPart Ω U m p g.1)
  have hf : Function.Injective f := by
    intro g h hgh
    apply Subtype.ext
    apply eq_of_parts Ω U m p
    · exact (criticalProfileOccurrenceEquiv p).injective
        (congrArg (fun x => x.1.1) hgh)
    · exact congrArg Prod.snd hgh
  calc
    _ ≤ Nat.card ((criticalOccurrenceProductQuotient p).ker × RestProduct U m) :=
      Nat.card_le_card_of_injective f hf
    _ = _ := by rw [Nat.card_prod, criticalOccurrenceProductQuotient_ker_card]

/-- A subgroup has order at most the kernel bound times its number of homomorphisms to `C_2`. -/
theorem card_le_mul_card_hom (p : CriticalProfile) (H : Subgroup (OriginalProduct Ω U p m)) :
    Nat.card H ≤ 2 ^ p.kernelRank * Nat.card (RestProduct U m) *
      Nat.card (H →* Multiplicative (ZMod 2)) := by
  let φ := (quotient Ω U m p).comp H.subtype
  have hsplit := Subgroup.card_ker_mul_card_range φ
  have hker : Nat.card φ.ker ≤ Nat.card (quotient Ω U m p).ker := by
    apply Nat.card_le_card_of_injective
      (fun x : φ.ker => (⟨x.1.1, x.2⟩ : (quotient Ω U m p).ker))
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : (quotient Ω U m p).ker => z.1) hxy
  have hrange := card_range_le_card_hom φ
  rw [← hsplit]
  exact Nat.mul_le_mul (hker.trans (card_quotient_ker_le Ω U m p)) hrange

end Quotient

/-! ### Adding one `C_2` block -/

section Graph

variable {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) (m : ι → ℕ)

/-- The full subgroups of the mixed product of `p`. -/
abbrev FullFamily (p : CriticalProfile) :=
  {H : Subgroup (OriginalProduct Ω U p m) // OrbitProfileProductFull (multiplicity p m) (action Ω U) H}

/-- The element of the product with one more `C_2` block. -/
def graphHom (p : CriticalProfile) (H : Subgroup (OriginalProduct Ω U p m))
    (h : H →* Multiplicative (ZMod 2)) : H →* OriginalProduct Ω U p.addC2 m :=
  (assemble Ω U m p.addC2).toMonoidHom.comp
    (MonoidHom.prod ((criticalAddC2ProductEquiv p).toMonoidHom.comp
      (MonoidHom.prod h ((critPart Ω U m p).comp H.subtype)))
      ((restPart Ω U m p).comp H.subtype))

/-- Forget the new block. -/
def forget (p : CriticalProfile) : OriginalProduct Ω U p.addC2 m →* OriginalProduct Ω U p m :=
  (assemble Ω U m p).toMonoidHom.comp
    (MonoidHom.prod ((MonoidHom.snd _ _).comp
      ((criticalAddC2ProductEquiv p).symm.toMonoidHom.comp (critPart Ω U m p.addC2)))
      (restPart Ω U m p.addC2))

/-- Read the new block. -/
def head (p : CriticalProfile) : OriginalProduct Ω U p.addC2 m →* Multiplicative (ZMod 2) :=
  (MonoidHom.fst _ _).comp
    ((criticalAddC2ProductEquiv p).symm.toMonoidHom.comp (critPart Ω U m p.addC2))

theorem forget_graphHom (p : CriticalProfile) (H : Subgroup (OriginalProduct Ω U p m))
    (h : H →* Multiplicative (ZMod 2)) (x : H) :
    forget Ω U m p (graphHom Ω U m p H h x) = x.1 := by
  unfold forget graphHom
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.prod_apply, critPart_assemble, restPart_assemble, MulEquiv.symm_apply_apply,
    MonoidHom.coe_snd, Subgroup.coe_subtype]
  exact assemble_parts Ω U m p x.1

theorem head_graphHom (p : CriticalProfile) (H : Subgroup (OriginalProduct Ω U p m))
    (h : H →* Multiplicative (ZMod 2)) (x : H) :
    head Ω U m p (graphHom Ω U m p H h x) = h x := by
  unfold head graphHom
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.prod_apply, critPart_assemble, MulEquiv.symm_apply_apply, MonoidHom.coe_fst]

theorem graphHom_injective (p : CriticalProfile) (H : Subgroup (OriginalProduct Ω U p m))
    (h : H →* Multiplicative (ZMod 2)) : Function.Injective (graphHom Ω U m p H h) := by
  intro x y hxy
  apply Subtype.ext
  rw [← forget_graphHom Ω U m p H h x, ← forget_graphHom Ω U m p H h y, hxy]

/-- The graph of a homomorphism `H → C_2`. -/
def graph (p : CriticalProfile) (H : Subgroup (OriginalProduct Ω U p m))
    (h : H →* Multiplicative (ZMod 2)) : Subgroup (OriginalProduct Ω U p.addC2 m) :=
  (graphHom Ω U m p H h).range

theorem card_graph (p : CriticalProfile) (H : Subgroup (OriginalProduct Ω U p m))
    (h : H →* Multiplicative (ZMod 2)) : Nat.card (graph Ω U m p H h) = Nat.card H :=
  (Nat.card_congr (MonoidHom.ofInjective (graphHom_injective Ω U m p H h)).toEquiv).symm

theorem range_comp_subtype {G N : Type*} [Group G] [Group N] (f : G →* N) (H : Subgroup G) :
    (f.comp H.subtype).range = H.map f := by
  ext y
  simp only [MonoidHom.mem_range, MonoidHom.coe_comp, Function.comp_apply,
    Subgroup.coe_subtype, Subgroup.mem_map, Subtype.exists, exists_prop]

/-- A nontrivial homomorphism to `C_2` is onto. -/
theorem range_eq_top_of_ne_one {G : Type*} [Group G] (h : G →* Multiplicative (ZMod 2))
    (hh : h ≠ 1) : h.range = ⊤ := by
  have hz : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
  obtain ⟨x, hx⟩ : ∃ x, h x ≠ 1 := by
    by_contra hne
    push Not at hne
    exact hh (MonoidHom.ext hne)
  apply top_unique
  intro z _
  rcases hz z with rfl | rfl
  · exact one_mem _
  · rcases hz (h x) with hx1 | hx1
    · exact absurd hx1 hx
    · exact ⟨x, hx1⟩

/-- The graph of a nontrivial homomorphism of a full subgroup is full. -/
theorem graph_full (p : CriticalProfile) (H : FullFamily Ω U m p)
    (h : H.1 →* Multiplicative (ZMod 2)) (hh : h ≠ 1) :
    OrbitProfileProductFull (multiplicity p.addC2 m) (action Ω U) (graph Ω U m p H.1 h) := by
  have hH := (full_iff_parts Ω U m p H.1).mp H.2
  apply (full_iff_parts Ω U m p.addC2 _).mpr
  let L := (MonoidHom.prod h ((critPart Ω U m p).comp H.1.subtype)).range
  have hcrit : (graph Ω U m p H.1 h).map (critPart Ω U m p.addC2) =
      L.map (criticalAddC2ProductEquiv p).toMonoidHom := by
    unfold graph
    rw [MonoidHom.map_range, MonoidHom.map_range]
    rfl
  have hrest : (graph Ω U m p H.1 h).map (restPart Ω U m p.addC2) =
      H.1.map (restPart Ω U m p) := by
    unfold graph
    rw [MonoidHom.map_range, ← range_comp_subtype]
    rfl
  constructor
  · rw [hcrit, criticalAddC2Product_full_iff]
    constructor
    · change L.map (MonoidHom.fst _ _) = ⊤
      rw [MonoidHom.map_range]
      exact range_eq_top_of_ne_one _ hh
    · change OrbitProfileProductFull p.multiplicity criticalActionSubgroup
        (L.map (MonoidHom.snd _ _))
      rw [MonoidHom.map_range]
      have he : (MonoidHom.snd _ _).comp
          (MonoidHom.prod h ((critPart Ω U m p).comp H.1.subtype)) =
          (critPart Ω U m p).comp H.1.subtype := rfl
      rw [he, range_comp_subtype]
      exact hH.1
  · rw [hrest]
    exact hH.2

/-- The pairs of a full subgroup and a nontrivial homomorphism to `C_2`. -/
abbrev GraphData (p : CriticalProfile) :=
  Σ H : FullFamily Ω U m p, {h : H.1 →* Multiplicative (ZMod 2) // h ≠ 1}

/-- The graph, as a full subgroup for the profile with one more `C_2` block. -/
def graphMap (p : CriticalProfile) : GraphData Ω U m p → FullFamily Ω U m p.addC2 :=
  fun z => ⟨graph Ω U m p z.1.1 z.2.1, graph_full Ω U m p z.1 z.2.1 z.2.2⟩

theorem graph_map_forget (p : CriticalProfile) (H : Subgroup (OriginalProduct Ω U p m))
    (h : H →* Multiplicative (ZMod 2)) : (graph Ω U m p H h).map (forget Ω U m p) = H := by
  unfold graph
  rw [MonoidHom.map_range]
  have he : (forget Ω U m p).comp (graphHom Ω U m p H h) = H.subtype := by
    apply MonoidHom.ext
    intro x
    exact forget_graphHom Ω U m p H h x
  rw [he]
  ext y
  simp

theorem graphMap_injective (p : CriticalProfile) : Function.Injective (graphMap Ω U m p) := by
  rintro ⟨H, h, hh⟩ ⟨H', h', hh'⟩ he
  have hg : graph Ω U m p H.1 h = graph Ω U m p H'.1 h' :=
    congrArg (fun K : FullFamily Ω U m p.addC2 => K.1) he
  have hH : H = H' := by
    apply Subtype.ext
    rw [← graph_map_forget Ω U m p H.1 h, ← graph_map_forget Ω U m p H'.1 h', hg]
  subst hH
  have hhh : h = h' := by
    ext x
    have hmem : graphHom Ω U m p H.1 h x ∈ graph Ω U m p H.1 h' := by
      rw [← hg]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hmem
    have hyx : y = x := by
      apply Subtype.ext
      rw [← forget_graphHom Ω U m p H.1 h' y, hy, forget_graphHom]
    subst hyx
    have := congrArg (head Ω U m p) hy
    rw [head_graphHom, head_graphHom] at this
    exact congrArg Multiplicative.toAdd this.symm
  subst hhh
  rfl

end Graph

/-! ### The weighted recursion -/

section Recursion

variable {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) (m : ι → ℕ)

/-- The kernel bound `κ = 2^t |carriers|`. -/
def kernelBound (p : CriticalProfile) : ℝ :=
  (2 : ℝ) ^ p.kernelRank * Nat.card (RestProduct U m)

theorem kernelBound_nonneg (p : CriticalProfile) : 0 ≤ kernelBound Ω U m p := by
  unfold kernelBound
  positivity

theorem kernelBound_addC2 (p : CriticalProfile) :
    kernelBound Ω U m p.addC2 = kernelBound Ω U m p := rfl

/-- The order-weighted sum over the full subgroups. -/
def orderSum (s : ℕ) (p : CriticalProfile) : ℝ :=
  ∑ᶠ H : FullFamily Ω U m p, (Nat.card H.1 : ℝ) ^ s

theorem orderSum_nonneg (s : ℕ) (p : CriticalProfile) : 0 ≤ orderSum Ω U m s p :=
  finsum_nonneg fun _ => by positivity

theorem card_hom_eq (G : Type*) [Group G] [Finite G] :
    (Nat.card (G →* Multiplicative (ZMod 2)) : ℝ) =
      1 + Nat.card {h : G →* Multiplicative (ZMod 2) // h ≠ 1} := by
  haveI : Finite (G →* Multiplicative (ZMod 2)) :=
    Finite.of_injective (fun φ : G →* Multiplicative (ZMod 2) => (φ : G → Multiplicative (ZMod 2)))
      DFunLike.coe_injective
  letI := Fintype.ofFinite (G →* Multiplicative (ZMod 2))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have h1 : 1 ≤ Fintype.card (G →* Multiplicative (ZMod 2)) := Fintype.card_pos
  push_cast [Nat.cast_sub h1]
  ring

/-- One step of the recursion. -/
theorem orderSum_succ_le (s : ℕ) (p : CriticalProfile) :
    orderSum Ω U m (s + 1) p ≤
      kernelBound Ω U m p * (orderSum Ω U m s p + orderSum Ω U m s p.addC2) := by
  unfold orderSum
  have hstep (H : FullFamily Ω U m p) : (Nat.card H.1 : ℝ) ^ (s + 1) ≤
      kernelBound Ω U m p * ((Nat.card H.1 : ℝ) ^ s +
        Nat.card {h : H.1 →* Multiplicative (ZMod 2) // h ≠ 1} * (Nat.card H.1 : ℝ) ^ s) := by
    have hc : (Nat.card H.1 : ℝ) ≤ kernelBound Ω U m p *
        Nat.card (H.1 →* Multiplicative (ZMod 2)) := by
      unfold kernelBound
      exact_mod_cast card_le_mul_card_hom Ω U m p H.1
    rw [card_hom_eq] at hc
    calc
      (Nat.card H.1 : ℝ) ^ (s + 1) = (Nat.card H.1 : ℝ) ^ s * Nat.card H.1 := pow_succ _ _
      _ ≤ (Nat.card H.1 : ℝ) ^ s * (kernelBound Ω U m p *
          (1 + Nat.card {h : H.1 →* Multiplicative (ZMod 2) // h ≠ 1})) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  have hgraph : ∑ᶠ H : FullFamily Ω U m p,
      (Nat.card {h : H.1 →* Multiplicative (ZMod 2) // h ≠ 1} : ℝ) * (Nat.card H.1 : ℝ) ^ s ≤
      ∑ᶠ K : FullFamily Ω U m p.addC2, (Nat.card K.1 : ℝ) ^ s := by
    have hsig : ∑ᶠ z : GraphData Ω U m p, (Nat.card z.1.1 : ℝ) ^ s =
        ∑ᶠ H : FullFamily Ω U m p,
          (Nat.card {h : H.1 →* Multiplicative (ZMod 2) // h ≠ 1} : ℝ) *
            (Nat.card H.1 : ℝ) ^ s := by
      haveI : ∀ H : FullFamily Ω U m p,
          Finite {h : H.1 →* Multiplicative (ZMod 2) // h ≠ 1} := fun H =>
        Finite.of_injective (fun φ : {h : H.1 →* Multiplicative (ZMod 2) // h ≠ 1} =>
          (φ.1 : H.1 → Multiplicative (ZMod 2)))
          (fun a b hab => Subtype.ext (DFunLike.coe_injective hab))
      rw [finsum_sigma_eq]
      apply finsum_congr
      intro H
      exact finsum_const_real ((Nat.card H.1 : ℝ) ^ s)
    rw [← hsig]
    apply finsum_le_of_injective (graphMap_injective Ω U m p) (fun _ => by positivity)
    intro z
    change (Nat.card z.1.1 : ℝ) ^ s ≤ (Nat.card (graph Ω U m p z.1.1 z.2.1) : ℝ) ^ s
    rw [card_graph]
  calc
    _ ≤ ∑ᶠ H : FullFamily Ω U m p, kernelBound Ω U m p * ((Nat.card H.1 : ℝ) ^ s +
        Nat.card {h : H.1 →* Multiplicative (ZMod 2) // h ≠ 1} * (Nat.card H.1 : ℝ) ^ s) :=
      finsum_le_finsum_of_le hstep
    _ = kernelBound Ω U m p * (∑ᶠ H : FullFamily Ω U m p, (Nat.card H.1 : ℝ) ^ s +
        ∑ᶠ H : FullFamily Ω U m p,
          Nat.card {h : H.1 →* Multiplicative (ZMod 2) // h ≠ 1} * (Nat.card H.1 : ℝ) ^ s) := by
      exact finsum_mul_add _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hgraph) (kernelBound_nonneg Ω U m p)

/-- The profile with `j` more `C_2` blocks. -/
def addC2Iterate (p : CriticalProfile) (j : ℕ) : CriticalProfile :=
  CriticalProfile.addC2^[j] p

theorem addC2Iterate_succ (p : CriticalProfile) (j : ℕ) :
    addC2Iterate p (j + 1) = addC2Iterate p.addC2 j := by
  unfold addC2Iterate
  rw [Function.iterate_succ_apply]

theorem kernelBound_addC2Iterate (p : CriticalProfile) (j : ℕ) :
    kernelBound Ω U m (addC2Iterate p j) = kernelBound Ω U m p := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => rw [addC2Iterate_succ, ih, kernelBound_addC2]

/-- The weighted count is at most `(2κ)^s` times a common bound for the profiles with at most
`s` more `C_2` blocks. -/
theorem orderSum_le (s : ℕ) (p : CriticalProfile) (M : ℝ)
    (hM : ∀ j ≤ s, orderSum Ω U m 0 (addC2Iterate p j) ≤ M) :
    orderSum Ω U m s p ≤ (2 * kernelBound Ω U m p) ^ s * M := by
  induction s generalizing p with
  | zero =>
    simp only [pow_zero, one_mul]
    exact hM 0 le_rfl
  | succ s ih =>
    have h1 := ih p (fun j hj => hM j (by omega))
    have h2 := ih p.addC2 (fun j hj => by
      rw [← addC2Iterate_succ]
      exact hM (j + 1) (by omega))
    rw [kernelBound_addC2] at h2
    calc
      _ ≤ kernelBound Ω U m p * (orderSum Ω U m s p + orderSum Ω U m s p.addC2) :=
        orderSum_succ_le Ω U m s p
      _ ≤ kernelBound Ω U m p * ((2 * kernelBound Ω U m p) ^ s * M +
          (2 * kernelBound Ω U m p) ^ s * M) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (kernelBound_nonneg Ω U m p)
      _ = _ := by ring

end Recursion

/-! ### The model family -/

section Model

variable {ι : Type} [Fintype ι] (Ω : ι → Type) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (U : ∀ i, Subgroup (Equiv.Perm (Ω i))) (m : ι → ℕ)

/-- The full model subgroups correspond to the full subgroups of the product. -/
def modelEquiv (p : CriticalProfile) :
    ModelFamily Ω U p m (fun _ => True) ≃ FullFamily Ω U m p :=
  (modelEquivProduct Ω U p m (fun _ => True)).trans
    (Equiv.subtypeEquivRight (fun _ => by simp only [and_true]))

theorem card_modelEquiv (p : CriticalProfile) (K : ModelFamily Ω U p m (fun _ => True)) :
    Nat.card (modelEquiv Ω U m p K).1 = Nat.card K.1 :=
  card_comap_of_le_range (orbitProfileProductAction_injective _ _)
    (orbitProfileFull_le_product_range K.2.1)

theorem model_orderSum (s : ℕ) (p : CriticalProfile) :
    ∑ᶠ K : ModelFamily Ω U p m (fun _ => True), (Nat.card K.1 : ℝ) ^ s =
      orderSum Ω U m s p := by
  unfold orderSum
  rw [← finsum_comp_equiv (modelEquiv Ω U m p)]
  exact finsum_congr fun K => by rw [card_modelEquiv]

theorem model_card (p : CriticalProfile) :
    (Nat.card (ModelFamily Ω U p m (fun _ => True)) : ℝ) = orderSum Ω U m 0 p := by
  rw [← model_orderSum Ω U m 0 p]
  simp only [pow_zero]
  rw [finsum_const_real, mul_one]

/-- The weighted model count, from the unweighted counts of the profiles with at most `s` more
`C_2` blocks. -/
theorem modelFamily_orderSum_le (s : ℕ) (p : CriticalProfile) (M : ℝ)
    (hM : ∀ j ≤ s,
      (Nat.card (ModelFamily Ω U (addC2Iterate p j) m (fun _ => True)) : ℝ) ≤ M) :
    ∑ᶠ K : ModelFamily Ω U p m (fun _ => True), (Nat.card K.1 : ℝ) ^ s ≤
      (2 * kernelBound Ω U m p) ^ s * M := by
  rw [model_orderSum]
  exact orderSum_le Ω U m s p M fun j hj => by rw [← model_card]; exact hM j hj

end Model

end SymmetricSubgroupAsymptotics.OrderMoments.CarrierModelOrderSum
