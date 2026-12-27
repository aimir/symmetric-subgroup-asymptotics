module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.TailInvariantImages
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.WeightedRigidity

@[expose] public section

/-!
# Terminal subgroups weighted by a power of their order

Let `G` be the critical product group, `π : G → F_2^r` its binary quotient with kernel `Z`, and
`T` a finite group. An actual subgroup `J` of `G × T` has an image `Y` in `F_2^r × T`, the graph
of a subspace `U` and a linear map `f` (`terminalGraphLinearClassification`). Its order is at
most `|Z| |Y|` (`card_le_ker_mul_map`), and `|Y| ≤ 2^{dim U} |T|`
(`card_terminalLinearQuotientGraph_le`). So the sum of `|J|^s` over the actual subgroups is at
most `(|Z| |T|)^s` times the sum over the graphs of `2^{s dim U}` times their image weight
(`sum_actual_pow_le_graphs`), and the same holds over the subgroups invariant under a symmetry
(`sum_invariant_pow_le_graphs`).

The incidence term of rank `u` satisfies `2^{s u} term(r, u, l) ≤ term(r + s, u, l)`
(`two_pow_mul_incidenceTerm_le`). So each weighted sum is bounded by the unweighted bound at rank
`r + s`. The actual subgroups give at most `(|Z| |T|)^s` times the terminal double sum at rank
`r + s` (`sum_actual_pow_le`). For the invariant subgroups, the image weights split as in
`tailInvariantSubgroups_card_le_split` (`sum_invariant_pow_le_split`): the small relation weights
over a family of supports give `K` times the double sum at rank `r + s` with `τ + k`
(`sum_tailSmallPowSum_le`), and the invariant graphs weighted by `2^{s dim U}` are at most the
invariant subspaces of `ρ × 1` weighted by `2^{s dim}` (`sum_invariantGraphs_pow_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace SymmetricSubgroupAsymptotics

attribute [local instance] Fintype.ofFinite

local instance {D F : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    [AddCommGroup F] [Module (ZMod 2) F] [Finite D] [Finite F] :
    Finite (D →ₗ[ZMod 2] F) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

local instance subgroupFinite {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

open Module

/-! ### Fibre sums -/

/-- A sum over a finite type, split by a map: if each term is at most a nonnegative bound on its
fibre and each fibre has at most `W` points, the sum is at most `∑ G W`. -/
theorem sum_le_sum_fibres {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y) (g : X → ℝ)
    (G W : Y → ℝ) (hg : ∀ x, g x ≤ G (F x)) (hG : ∀ y, 0 ≤ G y)
    (hW : ∀ y, (Nat.card {x // F x = y} : ℝ) ≤ W y) :
    ∑ x, g x ≤ ∑ y, G y * W y := by
  rw [← Finset.sum_fiberwise Finset.univ F g]
  apply Finset.sum_le_sum
  intro y _
  calc
    ∑ x ∈ Finset.univ.filter (fun x ↦ F x = y), g x ≤
        ∑ _x ∈ Finset.univ.filter (fun x ↦ F x = y), G y := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← (Finset.mem_filter.mp hx).2]
      exact hg x
    _ = ((Finset.univ.filter (fun x ↦ F x = y)).card : ℝ) * G y := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.card {x // F x = y} : ℝ) * G y := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ W y * G y := mul_le_mul_of_nonneg_right (hW y) (hG y)
    _ = G y * W y := mul_comm _ _

/-! ### Orders -/

/-- A graph has order at most `2^{dim U} |T|`. -/
theorem card_terminalLinearQuotientGraph_le {n : ℕ} (T : Type) [Group T] [Finite T]
    (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (f : BinaryAbelianization T →ₗ[ZMod 2] (Fin n → ZMod 2) ⧸ U) :
    Nat.card (terminalLinearQuotientGraph U f) ≤ 2 ^ finrank (ZMod 2) U * Nat.card T := by
  have hU : Nat.card U = 2 ^ finrank (ZMod 2) U := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rw [← hU, ← Nat.card_prod]
  choose l hl using fun t : T ↦
    U.mkQ_surjective (f (binaryAbelianizationMap T (Additive.ofMul t)))
  have hmem : ∀ y : terminalLinearQuotientGraph U f,
      Multiplicative.toAdd y.1.1 - l y.1.2 ∈ U := by
    intro y
    have hy := (mem_terminalLinearQuotientGraph U f y.1).mp y.2
    have h2 : U.mkQ (Multiplicative.toAdd y.1.1) = U.mkQ (l y.1.2) := hy.symm.trans (hl y.1.2).symm
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at h2
    exact (Submodule.Quotient.eq U).mp h2
  refine Nat.card_le_card_of_injective
    (fun y : terminalLinearQuotientGraph U f ↦ ((⟨_, hmem y⟩ : U), y.1.2)) ?_
  intro y z h
  have h1 : Multiplicative.toAdd y.1.1 - l y.1.2 = Multiplicative.toAdd z.1.1 - l z.1.2 :=
    congrArg Subtype.val (congrArg Prod.fst h)
  have h2 : y.1.2 = z.1.2 := (congrArg Prod.snd h :)
  rw [h2] at h1
  have h3 : Multiplicative.toAdd y.1.1 = Multiplicative.toAdd z.1.1 := sub_left_inj.mp h1
  exact Subtype.ext (Prod.ext (Multiplicative.toAdd.injective h3) h2)

section Actual

variable {ι : Type} [Fintype ι] (a : ℕ) (χ : ι → Bool) (T : Type) [Group T]

/-- A subgroup of `G × T` has order at most the kernel of the binary quotient times its image. -/
theorem card_le_ker_mul_map (J : Subgroup (CriticalProductGroup a χ × T)) :
    Nat.card J ≤ Nat.card (criticalProductQuotient a χ).ker *
      Nat.card (J.map (terminalProductImageMap (T := T) (criticalProductQuotient a χ))) := by
  set φ := terminalProductImageMap (T := T) (criticalProductQuotient a χ) with hφ
  rw [← Subgroup.card_ker_mul_card_of_surjective (φ.subgroupMap_surjective J)]
  apply Nat.mul_le_mul_right
  have hker : ∀ x : (φ.subgroupMap J).ker,
      criticalProductQuotient a χ x.1.1.1 = 1 ∧ x.1.1.2 = 1 := by
    intro x
    have hx : φ x.1.1 = 1 := congrArg Subtype.val ((MonoidHom.mem_ker).mp x.2)
    exact Prod.ext_iff.mp hx
  refine Nat.card_le_card_of_injective
    (fun x ↦ (⟨x.1.1.1, (hker x).1⟩ : (criticalProductQuotient a χ).ker)) ?_
  intro x y h
  have h1 : x.1.1.1 = y.1.1.1 := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext (Prod.ext h1 ((hker x).2.trans (hker y).2.symm)))

variable [Finite T]

/-- The actual subgroups with a given image number at most the weight of the image. -/
theorem card_actualFibre_le (Y : TerminalFullImages (V := Fin (criticalProductRank a χ) → ZMod 2)
    (T := T)) :
    (Nat.card {H : TerminalActualSubgroups a χ T // terminalActualImage a χ T H = Y} : ℝ) ≤
      terminalOriginalImageWeight a χ T Y.1 := by
  unfold terminalOriginalImageWeight
  split_ifs with hY
  · let encode : {H : TerminalActualSubgroups a χ T // terminalActualImage a χ T H = Y} →
        {H : Subgroup (CriticalProductGroup a χ × T) //
          H.map (terminalProductImageMap (T := T) (criticalProductQuotient a χ)) = Y.1} :=
      fun H ↦ ⟨H.1.1, congrArg Subtype.val H.2⟩
    have hi : Function.Injective encode := by
      intro H H' h
      exact Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    exact_mod_cast Nat.card_le_card_of_injective encode hi
  · haveI : IsEmpty {H : TerminalActualSubgroups a χ T // terminalActualImage a χ T H = Y} := ⟨by
      intro H
      apply hY
      rw [← congrArg Subtype.val H.2]
      exact terminalActualImage_full a χ T H.1⟩
    simp

/-- Over the images, then over the graphs: a sum of `(K |Y|)^s W(Y)` over the images is at most
`(K |T|)^s` times the sum over the graphs of `2^{s dim U} W`. -/
theorem sum_images_pow_le_graphs {n : ℕ} (s : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (W : Subgroup (Multiplicative (Fin n → ZMod 2) × T) → ℝ) (hW : ∀ Y, 0 ≤ W Y) :
    ∑ Y : TerminalFullImages (V := Fin n → ZMod 2) (T := T), (K * Nat.card Y.1) ^ s * W Y.1 ≤
      (K * Nat.card T) ^ s *
        ∑ U : Submodule (ZMod 2) (Fin n → ZMod 2),
          ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin n → ZMod 2) ⧸ U,
            (2 : ℝ) ^ (s * finrank (ZMod 2) U) * W (terminalLinearQuotientGraph U f) := by
  haveI (U : Submodule (ZMod 2) (Fin n → ZMod 2)) : Finite ((Fin n → ZMod 2) ⧸ U) :=
    Finite.of_surjective U.mkQ U.mkQ_surjective
  calc
    _ = ∑ p : (Σ U : Submodule (ZMod 2) (Fin n → ZMod 2),
        BinaryAbelianization T →ₗ[ZMod 2] (Fin n → ZMod 2) ⧸ U),
          (K * Nat.card (terminalLinearQuotientGraph p.1 p.2)) ^ s *
            W (terminalLinearQuotientGraph p.1 p.2) :=
      (Fintype.sum_equiv (terminalGraphLinearClassification
        (V := Fin n → ZMod 2) (T := T)).symm _ _ (fun _ => rfl)).symm
    _ ≤ ∑ p : (Σ U : Submodule (ZMod 2) (Fin n → ZMod 2),
        BinaryAbelianization T →ₗ[ZMod 2] (Fin n → ZMod 2) ⧸ U),
          (K * Nat.card T) ^ s * ((2 : ℝ) ^ (s * finrank (ZMod 2) p.1) *
            W (terminalLinearQuotientGraph p.1 p.2)) := by
      apply Finset.sum_le_sum
      intro p _
      have hc : (Nat.card (terminalLinearQuotientGraph p.1 p.2) : ℝ) ≤
          2 ^ finrank (ZMod 2) p.1 * Nat.card T := by
        exact_mod_cast card_terminalLinearQuotientGraph_le T p.1 p.2
      have e : (K * Nat.card T) ^ s * (2 : ℝ) ^ (s * finrank (ZMod 2) p.1) =
          (K * (2 ^ finrank (ZMod 2) p.1 * Nat.card T)) ^ s := by
        rw [mul_comm s, pow_mul, ← mul_pow]
        ring
      have h1 : (K * Nat.card (terminalLinearQuotientGraph p.1 p.2)) ^ s ≤
          (K * Nat.card T) ^ s * (2 : ℝ) ^ (s * finrank (ZMod 2) p.1) := by
        rw [e]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hc hK) s
      calc
        _ ≤ ((K * Nat.card T) ^ s * (2 : ℝ) ^ (s * finrank (ZMod 2) p.1)) *
            W (terminalLinearQuotientGraph p.1 p.2) := mul_le_mul_of_nonneg_right h1 (hW _)
        _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum, Fintype.sum_sigma]

/-- The actual subgroups weighted by `|J|^s`: at most `(|Z| |T|)^s` times the graphs weighted by
`2^{s dim U}` times their image weights. -/
theorem sum_actual_pow_le_graphs (s : ℕ) :
    ∑ H : TerminalActualSubgroups a χ T, (Nat.card H.1 : ℝ) ^ s ≤
      ((Nat.card (criticalProductQuotient a χ).ker : ℝ) * Nat.card T) ^ s *
        ∑ U : Submodule (ZMod 2) (Fin (criticalProductRank a χ) → ZMod 2),
          ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin (criticalProductRank a χ) → ZMod 2) ⧸ U,
            (2 : ℝ) ^ (s * finrank (ZMod 2) U) *
              terminalOriginalImageWeight a χ T (terminalLinearQuotientGraph U f) := by
  set K := (Nat.card (criticalProductQuotient a χ).ker : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  refine le_trans ?_ (sum_images_pow_le_graphs T s K hK (terminalOriginalImageWeight a χ T)
    (terminalOriginalImageWeight_nonneg a χ T))
  refine sum_le_sum_fibres (terminalActualImage a χ T) (fun H ↦ (Nat.card H.1 : ℝ) ^ s)
    (fun Y ↦ (K * Nat.card Y.1) ^ s) (fun Y ↦ terminalOriginalImageWeight a χ T Y.1)
    ?_ (fun Y ↦ by positivity) (card_actualFibre_le a χ T)
  intro H
  have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_ker_mul_map a χ T H.1)
  rw [Nat.cast_mul] at hc
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc s

end Actual

/-! ### Sums by rank -/

section Rank

variable (T : Type) [Group T] [Finite T]

/-- A sum over the graphs weighted by `2^{s dim U}`, written by the rank of `U`. -/
theorem sum_graphs_pow_eq_rank (s n : ℕ)
    (W : Subgroup (Multiplicative (Fin n → ZMod 2) × T) → ℝ) :
    (∑ U : Submodule (ZMod 2) (Fin n → ZMod 2),
      ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin n → ZMod 2) ⧸ U,
        (2 : ℝ) ^ (s * finrank (ZMod 2) U) * W (terminalLinearQuotientGraph U f)) =
      ∑ u ∈ Finset.range (n + 1), (2 : ℝ) ^ (s * u) *
        ∑ U : {U : Submodule (ZMod 2) (Fin n → ZMod 2) // finrank (ZMod 2) U = u},
          ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin n → ZMod 2) ⧸ U.1,
            W (terminalLinearQuotientGraph U.1 f) := by
  haveI (U : Submodule (ZMod 2) (Fin n → ZMod 2)) : Finite ((Fin n → ZMod 2) ⧸ U) :=
    Finite.of_surjective U.mkQ U.mkQ_surjective
  rw [binary_subspace_sum_by_rank (fun U ↦ ∑ f : BinaryAbelianization T →ₗ[ZMod 2]
    (Fin n → ZMod 2) ⧸ U, (2 : ℝ) ^ (s * finrank (ZMod 2) U) * W (terminalLinearQuotientGraph U f))]
  simp only [Module.finrank_pi, Fintype.card_fin]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Finset.mul_sum, U.2]

/-- A sum over the graphs weighted by `2^{s dim U}`, written over the ordered records of each
rank. -/
theorem sum_graphs_pow_eq_records (s n : ℕ)
    (W : Subgroup (Multiplicative (Fin n → ZMod 2) × T) → ℝ) :
    (∑ U : Submodule (ZMod 2) (Fin n → ZMod 2),
      ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin n → ZMod 2) ⧸ U,
        (2 : ℝ) ^ (s * finrank (ZMod 2) U) * W (terminalLinearQuotientGraph U f)) =
      ∑ u ∈ Finset.range (n + 1), (2 : ℝ) ^ (s * u) *
        ((∑ p : TerminalOrderedMaps (A := BinaryAbelianization T) (V := Fin n → ZMod 2) u,
            W (terminalRawRecordGroupMap u p.1).range) /
          (terminalRecordDivisor u (binaryCharacterRank T) : ℝ)) := by
  rw [sum_graphs_pow_eq_rank]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hd : (0 : ℝ) < (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by
    exact_mod_cast terminalRecordDivisor_pos u (binaryCharacterRank T)
  rw [terminalRankRecords_weight_sum (V := Fin n → ZMod 2) (T := T) u W,
    mul_div_cancel_left₀ _ hd.ne']

theorem incidenceTerm_nonneg (r c d τ u l : ℕ) (hl : l ≤ c) :
    0 ≤ terminalRecordIncidenceTerm r c d τ u l := by
  have hg : 0 ≤ (binaryGaussianCoefficient c l : ℝ) := by
    exact_mod_cast (binaryGaussianCoefficient_pos hl).le
  unfold terminalRecordIncidenceTerm
  positivity

/-- The incidence term of rank `u`, times `2^{s u}`, is at most the term at rank `r + s`. -/
theorem two_pow_mul_incidenceTerm_le (r c d τ u l s : ℕ) (hl : l ≤ c) (hr : 2 * l ≤ r) :
    (2 : ℝ) ^ (s * u) * terminalRecordIncidenceTerm r c d τ u l ≤
      terminalRecordIncidenceTerm (r + s) c d τ u l := by
  have h0 := incidenceTerm_nonneg r c d τ u l hl
  have he : terminalRecordIncidenceTerm (r + s) c d τ u l =
      (2 : ℝ) ^ ((u + d) * s) * terminalRecordIncidenceTerm r c d τ u l := by
    unfold terminalRecordIncidenceTerm
    rw [show r + s - 2 * l = (r - 2 * l) + s by omega, mul_add, pow_add]
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ h0
  apply pow_le_pow_right₀ (by norm_num)
  calc s * u = u * s := mul_comm _ _
    _ ≤ (u + d) * s := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- The incidence terms weighted by `2^{s u}` are at most the terminal double sum at rank
`r + s`. -/
theorem sum_two_pow_incidence_le (r c d τ s : ℕ) (hc : 2 * c ≤ r) :
    ∑ u ∈ Finset.range (r + 1), (2 : ℝ) ^ (s * u) *
        ∑ l ∈ Finset.range (c + 1), terminalRecordIncidenceTerm r c d τ u l ≤
      terminalGaussianDoubleSum (r + s) c d τ := by
  refine le_trans ?_ (terminalRecordIncidenceSum_le (r + s) c d τ (by omega))
  calc
    _ ≤ ∑ u ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (c + 1),
          terminalRecordIncidenceTerm (r + s) c d τ u l := by
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l hl
      have hl' : l ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact two_pow_mul_incidenceTerm_le r c d τ u l s hl' (by omega)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro u _ _
      exact Finset.sum_nonneg fun l hl ↦
        incidenceTerm_nonneg _ _ _ _ _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))

end Rank

/-! ### The actual subgroups -/

section Bounds

variable {ι : Type} [Fintype ι] (a : ℕ) (χ : ι → Bool) (T : Type) [Group T] [Finite T]

/-- The actual subgroups weighted by `|J|^s` are at most `(|Z| |T|)^s` times the terminal double
sum at rank `r + s`. -/
theorem sum_actual_pow_le (s : ℕ) :
    ∑ H : TerminalActualSubgroups a χ T, (Nat.card H.1 : ℝ) ^ s ≤
      ((Nat.card (criticalProductQuotient a χ).ker : ℝ) * Nat.card T) ^ s *
        terminalGaussianDoubleSum (criticalProductRank a χ + s) (Fintype.card ι)
          (binaryCharacterRank T) (finrank (ZMod 2) (terminalRestrictedInflationKernel T)) := by
  refine (sum_actual_pow_le_graphs a χ T s).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_graphs_pow_eq_rank T s _ (terminalOriginalImageWeight a χ T)]
  refine le_trans (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
    (terminalRankImageWeight_le_incidence a χ T u) (by positivity)) ?_
  exact sum_two_pow_incidence_le _ _ _ _ s (terminalCritical_two_card_le_rank a χ)

/-- The small relation weights of the ordered records, weighted by `2^{s u}`. -/
def tailSmallPowSum (s q : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (criticalProductRank a χ + 1), (2 : ℝ) ^ (s * u) *
    ((∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
        (V := Fin (criticalProductRank a χ) → ZMod 2) u,
      tailSmallRecordWeight a χ T u q p.1) /
      (terminalRecordDivisor u (binaryCharacterRank T) : ℝ))

theorem tailSmallPowSum_nonneg (s q : ℕ) : 0 ≤ tailSmallPowSum a χ T s q :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ tailSmallRecordWeight_nonneg a χ T _ _ _) (Nat.cast_nonneg _))

/-- Over a family of supports with few small members, the weighted small relation weights are at
most `K` times the terminal double sum at rank `r + s` with `τ + k`. -/
theorem sum_tailSmallPowSum_le {κ : Type*} [Fintype κ] (s k : ℕ) (q : κ → ℕ) {K X : ℝ}
    (hX : 0 ≤ X) (hXk : X ^ 256 ≤ (2 : ℝ) ^ k)
    (hK : ∀ n, (∑ i, if q i < n then (1 : ℝ) else 0) ≤ K * X ^ n) :
    ∑ i, tailSmallPowSum a χ T s (q i) ≤
      K * terminalGaussianDoubleSum (criticalProductRank a χ + s) (Fintype.card ι)
        (binaryCharacterRank T)
        (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) := by
  have hK0 : 0 ≤ K := by
    have h := hK 0
    simp only [Nat.not_lt_zero, if_false, Finset.sum_const_zero, pow_zero, mul_one] at h
    exact h
  unfold tailSmallPowSum
  rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ Finset.range (criticalProductRank a χ + 1), (2 : ℝ) ^ (s * u) *
        ((∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a χ) → ZMod 2) u,
          ∑ i, tailSmallRecordWeight a χ T u (q i) p.1) /
          (terminalRecordDivisor u (binaryCharacterRank T) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
    _ ≤ ∑ u ∈ Finset.range (criticalProductRank a χ + 1), (2 : ℝ) ^ (s * u) *
        (K * ∑ l ∈ Finset.range (Fintype.card ι + 1),
          terminalRecordIncidenceTerm (criticalProductRank a χ) (Fintype.card ι)
            (binaryCharacterRank T)
            (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) u l) := by
      apply Finset.sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd : (0 : ℝ) ≤ (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by positivity
      have h1 : (∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a χ) → ZMod 2) u,
          ∑ i, tailSmallRecordWeight a χ T u (q i) p.1) ≤
          K * ∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a χ) → ZMod 2) u,
            terminalScaledOrderedWeight a χ u k T p.1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ ↦ sum_tailSmallRecordWeight_le a χ T u k q hX hXk hK p.1
      have h2 := div_le_div_of_nonneg_right
        ((terminalScaledOrderedWeight_sum_le a χ u k T).trans
          (terminalScaledWeightedMaps_le a χ u k T)) hd
      have h3 : (∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a χ) → ZMod 2) u,
            terminalScaledOrderedWeight a χ u k T p.1) /
            (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) ≤
          ∑ l ∈ Finset.range (Fintype.card ι + 1),
            terminalRecordIncidenceTerm (criticalProductRank a χ) (Fintype.card ι)
              (binaryCharacterRank T)
              (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) u l := by
        simpa only [terminalRecordIncidenceTerm, Finset.sum_div] using h2
      calc
        _ ≤ (K * ∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a χ) → ZMod 2) u,
            terminalScaledOrderedWeight a χ u k T p.1) /
            (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) :=
          div_le_div_of_nonneg_right h1 hd
        _ = K * ((∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a χ) → ZMod 2) u,
            terminalScaledOrderedWeight a χ u k T p.1) /
            (terminalRecordDivisor u (binaryCharacterRank T) : ℝ)) := mul_div_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hK0
    _ = K * ∑ u ∈ Finset.range (criticalProductRank a χ + 1), (2 : ℝ) ^ (s * u) *
        ∑ l ∈ Finset.range (Fintype.card ι + 1),
          terminalRecordIncidenceTerm (criticalProductRank a χ) (Fintype.card ι)
            (binaryCharacterRank T)
            (finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) u l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_two_pow_incidence_le _ _ _ _ s (terminalCritical_two_card_le_rank a χ)) hK0

/-! ### The invariant subgroups -/

variable (ψ : CriticalProductGroup a χ →* CriticalProductGroup a χ)
  (ρ : (Fin (criticalProductRank a χ) → ZMod 2) →ₗ[ZMod 2] (Fin (criticalProductRank a χ) → ZMod 2))
  (hψ : ∀ g, Multiplicative.toAdd (criticalProductQuotient a χ (ψ g)) =
    ρ (Multiplicative.toAdd (criticalProductQuotient a χ g)))

include hψ in
/-- The invariant actual subgroups with a given image number at most its invariant weight. -/
theorem card_invariantFibre_le
    (Y : TerminalFullImages (V := Fin (criticalProductRank a χ) → ZMod 2) (T := T)) :
    (Nat.card {H : {H : TerminalActualSubgroups a χ T // TailInvariant a χ T ψ H.1} //
      terminalActualImage a χ T H.1 = Y} : ℝ) ≤ tailInvariantImageWeight a χ T ρ Y.1 := by
  unfold tailInvariantImageWeight
  by_cases hY : TailGraphInvariant T ρ Y.1
  · rw [if_pos hY]
    unfold terminalOriginalImageWeight
    split_ifs with hfull
    · let encode : {H : {H : TerminalActualSubgroups a χ T // TailInvariant a χ T ψ H.1} //
            terminalActualImage a χ T H.1 = Y} →
          {H : Subgroup (CriticalProductGroup a χ × T) //
            H.map (terminalProductImageMap (T := T) (criticalProductQuotient a χ)) = Y.1} :=
        fun H ↦ ⟨H.1.1.1, congrArg Subtype.val H.2⟩
      have hi : Function.Injective encode := by
        intro H H' h
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (Subtype.ext h'))
      exact_mod_cast Nat.card_le_card_of_injective encode hi
    · haveI : IsEmpty {H : {H : TerminalActualSubgroups a χ T // TailInvariant a χ T ψ H.1} //
          terminalActualImage a χ T H.1 = Y} := ⟨by
        intro H
        apply hfull
        rw [← congrArg Subtype.val H.2]
        exact terminalActualImage_full a χ T H.1.1⟩
      simp
  · rw [if_neg hY]
    haveI : IsEmpty {H : {H : TerminalActualSubgroups a χ T // TailInvariant a χ T ψ H.1} //
        terminalActualImage a χ T H.1 = Y} := ⟨by
      intro H
      apply hY
      rw [← congrArg Subtype.val H.2]
      exact tailImage_invariant a χ T ψ ρ hψ H.1.2⟩
    simp

theorem tailInvariantImageWeight_nonneg' (Y : Subgroup (Multiplicative
    (Fin (criticalProductRank a χ) → ZMod 2) × T)) : 0 ≤ tailInvariantImageWeight a χ T ρ Y := by
  unfold tailInvariantImageWeight
  split_ifs
  · exact terminalOriginalImageWeight_nonneg a χ T Y
  · exact le_rfl

include hψ in
/-- The invariant actual subgroups weighted by `|J|^s`. -/
theorem sum_invariant_pow_le_graphs (s : ℕ) :
    ∑ H : {H : TerminalActualSubgroups a χ T // TailInvariant a χ T ψ H.1},
        (Nat.card H.1.1 : ℝ) ^ s ≤
      ((Nat.card (criticalProductQuotient a χ).ker : ℝ) * Nat.card T) ^ s *
        ∑ U : Submodule (ZMod 2) (Fin (criticalProductRank a χ) → ZMod 2),
          ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin (criticalProductRank a χ) → ZMod 2) ⧸ U,
            (2 : ℝ) ^ (s * finrank (ZMod 2) U) *
              tailInvariantImageWeight a χ T ρ (terminalLinearQuotientGraph U f) := by
  let X := {H : TerminalActualSubgroups a χ T // TailInvariant a χ T ψ H.1}
  let F : X → TerminalFullImages (V := Fin (criticalProductRank a χ) → ZMod 2) (T := T) :=
    fun H ↦ terminalActualImage a χ T H.1
  have hg : ∀ H : X, (Nat.card H.1.1 : ℝ) ^ s ≤
      ((Nat.card (criticalProductQuotient a χ).ker : ℝ) * Nat.card (F H).1) ^ s := by
    intro H
    have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_ker_mul_map a χ T H.1.1)
    rw [Nat.cast_mul] at hc
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc s
  have key := sum_le_sum_fibres (X := X) F (fun H ↦ (Nat.card H.1.1 : ℝ) ^ s)
    (fun Y ↦ ((Nat.card (criticalProductQuotient a χ).ker : ℝ) * Nat.card Y.1) ^ s)
    (fun Y ↦ tailInvariantImageWeight a χ T ρ Y.1) hg (fun Y ↦ by positivity)
    (card_invariantFibre_le a χ T ψ ρ hψ)
  exact key.trans (sum_images_pow_le_graphs T s _ (Nat.cast_nonneg _)
    (tailInvariantImageWeight a χ T ρ) (tailInvariantImageWeight_nonneg' a χ T ρ))

include hψ in
/-- The invariant actual subgroups weighted by `|J|^s`: the large relations times the invariant
graphs weighted by `2^{s dim U}`, plus the weighted small relation weights. -/
theorem sum_invariant_pow_le_split (s q : ℕ) :
    ∑ H : {H : TerminalActualSubgroups a χ T // TailInvariant a χ T ψ H.1},
        (Nat.card H.1.1 : ℝ) ^ s ≤
      ((Nat.card (criticalProductQuotient a χ).ker : ℝ) * Nat.card T) ^ s *
        (tailLargeRelations ι (criticalProductRank a χ + binaryCharacterRank T) q *
            ∑ U : Submodule (ZMod 2) (Fin (criticalProductRank a χ) → ZMod 2),
              ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin (criticalProductRank a χ) → ZMod 2) ⧸ U,
                (2 : ℝ) ^ (s * finrank (ZMod 2) U) *
                  (if TailGraphInvariant T ρ (terminalLinearQuotientGraph U f) then (1 : ℝ)
                    else 0) +
          tailSmallPowSum a χ T s q) := by
  set L := tailLargeRelations ι (criticalProductRank a χ + binaryCharacterRank T) q
  have hL : 0 ≤ L := tailLargeRelations_nonneg _ _ _
  refine (sum_invariant_pow_le_graphs a χ T ψ ρ hψ s).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_graphs_pow_eq_records T s _ (tailInvariantImageWeight a χ T ρ)]
  have hind := sum_graphs_pow_eq_records T s _
    (fun Y ↦ L * (if TailGraphInvariant T ρ Y then (1 : ℝ) else 0))
  calc
    _ ≤ ∑ u ∈ Finset.range (criticalProductRank a χ + 1), (2 : ℝ) ^ (s * u) *
        ((∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a χ) → ZMod 2) u,
          (L * (if TailGraphInvariant T ρ (terminalRawRecordGroupMap u p.1).range then (1 : ℝ)
              else 0) +
            tailSmallRecordWeight a χ T u q p.1)) /
          (terminalRecordDivisor u (binaryCharacterRank T) : ℝ)) := by
      apply Finset.sum_le_sum
      intro u hu
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd : (0 : ℝ) ≤ (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by positivity
      apply div_le_div_of_nonneg_right _ hd
      apply Finset.sum_le_sum
      intro p _
      exact tailRecordWeight_le a χ T u q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))
        (TailGraphInvariant T ρ (terminalRawRecordGroupMap u p.1).range) p
    _ = (∑ U : Submodule (ZMod 2) (Fin (criticalProductRank a χ) → ZMod 2),
          ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin (criticalProductRank a χ) → ZMod 2) ⧸ U,
            (2 : ℝ) ^ (s * finrank (ZMod 2) U) *
              (L * (if TailGraphInvariant T ρ (terminalLinearQuotientGraph U f) then (1 : ℝ)
                else 0))) +
        tailSmallPowSum a χ T s q := by
      rw [hind]
      unfold tailSmallPowSum
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_add_distrib, add_div, mul_add]
    _ = _ := by
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      ring

end Bounds

/-! ### Invariant graphs -/

section Graphs

variable {n : ℕ} (T : Type) [Group T] [Finite T]

/-- A subspace lies in its graph, so the graph has at least its dimension. -/
theorem finrank_le_tailGraphSubspace {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [Finite A] (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (f : A →ₗ[ZMod 2] (Fin n → ZMod 2) ⧸ U) :
    finrank (ZMod 2) U ≤ finrank (ZMod 2) (tailGraphSubspace U f) := by
  haveI : FiniteDimensional (ZMod 2) A := Module.Finite.of_finite
  have hle : U.map (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) A) ≤ tailGraphSubspace U f := by
    rintro x ⟨v, hv, rfl⟩
    simp only [mem_tailGraphSubspace, LinearMap.inl_apply, map_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hv
  have he := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective
    (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) A) LinearMap.inl_injective U)
  rw [he]
  exact Submodule.finrank_mono hle

/-- The invariant graphs weighted by `2^{s dim U}` are at most the invariant subspaces of
`ρ × 1` weighted by `2^{s dim}`. -/
theorem sum_invariantGraphs_pow_le (ρ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (s : ℕ) :
    (∑ U : Submodule (ZMod 2) (Fin n → ZMod 2),
      ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin n → ZMod 2) ⧸ U,
        (2 : ℝ) ^ (s * finrank (ZMod 2) U) *
          (if TailGraphInvariant T ρ (terminalLinearQuotientGraph U f) then (1 : ℝ) else 0)) ≤
      ∑ Y : InvariantSubspaces (ρ.prodMap (LinearMap.id :
          BinaryAbelianization T →ₗ[ZMod 2] BinaryAbelianization T)),
        (2 : ℝ) ^ (s * finrank (ZMod 2) Y.1) := by
  haveI (U : Submodule (ZMod 2) (Fin n → ZMod 2)) : Finite ((Fin n → ZMod 2) ⧸ U) :=
    Finite.of_surjective U.mkQ U.mkQ_surjective
  let Gr := Σ U : Submodule (ZMod 2) (Fin n → ZMod 2),
    BinaryAbelianization T →ₗ[ZMod 2] (Fin n → ZMod 2) ⧸ U
  let P : Gr → Prop := fun x ↦ TailGraphInvariant T ρ (terminalLinearQuotientGraph x.1 x.2)
  let e : Gr → InvariantSubspaces (ρ.prodMap (LinearMap.id :
      BinaryAbelianization T →ₗ[ZMod 2] BinaryAbelianization T)) := fun x ↦
    if h : P x then ⟨tailGraphSubspace x.1 x.2, tailGraphSubspace_le_comap ρ x.1 x.2 h⟩
    else ⟨⊥, bot_le⟩
  have he : ∀ x, P x → (e x).1 = tailGraphSubspace x.1 x.2 := by
    intro x hx
    simp only [e, dif_pos hx]
  calc
    _ = ∑ x : Gr, (2 : ℝ) ^ (s * finrank (ZMod 2) x.1) * (if P x then (1 : ℝ) else 0) := by
      rw [Fintype.sum_sigma]
    _ = ∑ x ∈ Finset.univ.filter P, (2 : ℝ) ^ (s * finrank (ZMod 2) x.1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_injOn e ?_ (Finset.subset_univ _) ?_
        (fun Y _ _ ↦ by positivity)
      · intro x hx y hy h
        have hx' : P x := (Finset.mem_filter.mp hx).2
        have hy' : P y := (Finset.mem_filter.mp hy).2
        have h' := congrArg Subtype.val h
        rw [he x hx', he y hy'] at h'
        exact tailGraphSubspace_injective h'
      · intro x hx
        have hx' : P x := (Finset.mem_filter.mp hx).2
        rw [he x hx']
        exact pow_le_pow_right₀ (by norm_num)
          (Nat.mul_le_mul_left _ (finrank_le_tailGraphSubspace x.1 x.2))

end Graphs

end SymmetricSubgroupAsymptotics
