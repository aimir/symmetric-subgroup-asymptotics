module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ScaledTerminalIncidence
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.TailGraphRigidity

@[expose] public section

/-!
# Terminal subgroups invariant under a symmetry

Let `ψ` be an endomorphism of the critical product group `G` whose binary quotient map is a
linear map `ρ` (`criticalProductQuotient (ψ g) = ρ (criticalProductQuotient g)`). If an actual
subgroup of `G × T` is invariant under `ψ × 1`, then its image in `F_2^r × T` is invariant
under `ρ × 1` (`tailImage_invariant`). So the invariant actual subgroups number at most the
image weights of the invariant graphs (`tailInvariantSubgroups_card_le`).

The weight of a graph is a sum over relation subspaces `B` of `2^{(u+d) dim B}`
(`terminalOriginalImageWeight_record`). For a support `q`, the subspaces with
`256 dim B ≤ q` give at most `tailLargeRelations` for every graph, and we keep the invariance
of the graph: these terms are at most `tailLargeRelations` times the invariant subspaces of
`ρ × 1`. The other subspaces give `tailSmallRecordWeight` on each ordered record, and we drop
the invariance (`tailInvariantSubgroups_card_le_split`).

Over a family of supports with few small members, the small weights of one record are at most
its scaled weight (`sum_tailSmallRecordWeight_le`), so after the record divisor they are at
most the terminal double sum with `τ + k` in place of `τ` (`sum_tailSmall_le`). Finally
`tailLargeRelations ≤ 2 (2^{D/128})^q / φ` (`tailLargeRelations_le`).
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

open Module

section Relations

/-- The relation subspaces of dimension at most `q/256`, each with weight `2^{D dim B}`. -/
def tailLargeRelations (ι : Type) [Fintype ι] (D q : ℕ) : ℝ :=
  ∑ B : Submodule (ZMod 2) (ι → ZMod 2),
    if 256 * finrank (ZMod 2) B ≤ q then (2 : ℝ) ^ (D * finrank (ZMod 2) B) else 0

theorem tailLargeRelations_nonneg (ι : Type) [Fintype ι] (D q : ℕ) :
    0 ≤ tailLargeRelations ι D q :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- In each dimension `l ≤ q/256` there are at most `2^{l(t-l)}/φ` relation subspaces, and
`2^{l(t-l)} 2^{D l} 2^l ≤ (2^{D/128})^q` once `t + 1 ≤ D`. -/
theorem tailLargeRelations_le (ι : Type) [Fintype ι] (D q : ℕ) (hD : Fintype.card ι + 1 ≤ D) :
    tailLargeRelations ι D q ≤ 2 * eulerProduct⁻¹ * ((2 : ℝ) ^ ((D : ℝ) / 128)) ^ q := by
  have hφ := euler_positive
  set Z : ℝ := ((2 : ℝ) ^ ((D : ℝ) / 128)) ^ q with hZdef
  have hZ0 : 0 ≤ Z := by positivity
  unfold tailLargeRelations
  rw [binary_subspace_sum_by_rank (fun B : Submodule (ZMod 2) (ι → ZMod 2) ↦
    if 256 * finrank (ZMod 2) B ≤ q then (2 : ℝ) ^ (D * finrank (ZMod 2) B) else 0)]
  simp only [Module.finrank_pi]
  set t := Fintype.card ι with htdef
  calc
    _ = ∑ l ∈ Finset.range (t + 1), (binaryGaussianCoefficient t l : ℝ) *
        (if 256 * l ≤ q then (2 : ℝ) ^ (D * l) else 0) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.sum_congr rfl (fun (B : {B : Submodule (ZMod 2) (ι → ZMod 2) //
          finrank (ZMod 2) B = l}) _ ↦
        show (if 256 * finrank (ZMod 2) B.1 ≤ q then (2 : ℝ) ^ (D * finrank (ZMod 2) B.1)
          else 0) = (if 256 * l ≤ q then (2 : ℝ) ^ (D * l) else 0) by rw [B.2])]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hc := binary_subspace_rank_card (V := ι → ZMod 2) l
        (by simpa only [Module.finrank_pi] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
      simp only [Module.finrank_pi] at hc
      rw [hc]
    _ ≤ ∑ l ∈ Finset.range (t + 1), eulerProduct⁻¹ * (1 / 2 : ℝ) ^ l * Z := by
      apply Finset.sum_le_sum
      intro l hl
      have hlt : l ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      by_cases h : 256 * l ≤ q
      · rw [if_pos h]
        have hG := binaryGaussianCoefficient_le_quadratic t l hlt
        have hL : (2 : ℝ) ^ (l * (t - l)) * (2 : ℝ) ^ (D * l) ≤ (2 : ℝ) ^ ((t + D) * l) := by
          rw [← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          have : l * (t - l) ≤ l * t := Nat.mul_le_mul_left l (Nat.sub_le t l)
          calc
            l * (t - l) + D * l ≤ l * t + D * l := Nat.add_le_add_right this _
            _ = (t + D) * l := by ring
        have hE : (2 : ℝ) ^ ((t + D) * l) * (2 : ℝ) ^ l ≤ Z := by
          rw [hZdef, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ ((D : ℝ) / 128)) q,
            ← Real.rpow_mul (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          have h1 : (t : ℝ) + 1 ≤ D := by exact_mod_cast hD
          have h3 : (256 : ℝ) * l ≤ q := by exact_mod_cast h
          have h4 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          have h5 : ((t : ℝ) + D) * l + l ≤ 2 * D * l := by nlinarith
          have h6 : 2 * (D : ℝ) * l ≤ D / 128 * q := by
            have hD0 : (0 : ℝ) ≤ D / 128 := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h3 hD0]
          linarith
        have hE' : (2 : ℝ) ^ ((t + D) * l) ≤ (1 / 2 : ℝ) ^ l * Z := by
          rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          exact hE
        calc
          (binaryGaussianCoefficient t l : ℝ) * (2 : ℝ) ^ (D * l) ≤
              (eulerProduct⁻¹ * (2 : ℝ) ^ (l * (t - l))) * (2 : ℝ) ^ (D * l) :=
            mul_le_mul_of_nonneg_right hG (by positivity)
          _ = eulerProduct⁻¹ * ((2 : ℝ) ^ (l * (t - l)) * (2 : ℝ) ^ (D * l)) := by ring
          _ ≤ eulerProduct⁻¹ * ((1 / 2 : ℝ) ^ l * Z) :=
            mul_le_mul_of_nonneg_left (hL.trans hE') (inv_nonneg.mpr hφ.le)
          _ = _ := by ring
      · rw [if_neg h, mul_zero]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hφ.le) (by positivity)) hZ0
    _ = eulerProduct⁻¹ * Z * ∑ l ∈ Finset.range (t + 1), (1 / 2 : ℝ) ^ l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ ≤ eulerProduct⁻¹ * Z * 2 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr hφ.le) hZ0)
      calc
        _ ≤ ∑' l : ℕ, (1 / 2 : ℝ) ^ l :=
          summable_geometric_two.sum_le_tsum _ (fun _ _ ↦ by positivity)
        _ = 2 := tsum_geometric_two
    _ = _ := by ring

end Relations

variable {ι : Type} [Fintype ι] (a : ℕ) (s : ι → Bool) (T : Type) [Group T]

section Invariance

/-- A subgroup of `G × T` invariant under `ψ × 1`. -/
def TailInvariant (ψ : CriticalProductGroup a s →* CriticalProductGroup a s)
    (H : Subgroup (CriticalProductGroup a s × T)) : Prop :=
  ∀ x ∈ H, ((ψ x.1, x.2) : CriticalProductGroup a s × T) ∈ H

/-- A subgroup of `V × T` invariant under `ρ × 1`. -/
def TailGraphInvariant {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (ρ : V →ₗ[ZMod 2] V)
    (Y : Subgroup (Multiplicative V × T)) : Prop :=
  ∀ y ∈ Y, ((Multiplicative.ofAdd (ρ y.1.toAdd), y.2) : Multiplicative V × T) ∈ Y

variable (ψ : CriticalProductGroup a s →* CriticalProductGroup a s)
  (ρ : (Fin (criticalProductRank a s) → ZMod 2) →ₗ[ZMod 2] (Fin (criticalProductRank a s) → ZMod 2))
  (hψ : ∀ g, Multiplicative.toAdd (criticalProductQuotient a s (ψ g)) =
    ρ (Multiplicative.toAdd (criticalProductQuotient a s g)))

include hψ in
/-- The image of an invariant subgroup is invariant. -/
theorem tailImage_invariant {H : Subgroup (CriticalProductGroup a s × T)}
    (hH : TailInvariant a s T ψ H) :
    TailGraphInvariant T ρ (H.map (terminalProductImageMap (T := T) (criticalProductQuotient a s))) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
  refine Subgroup.mem_map.mpr ⟨(ψ x.1, x.2), hH x hx, ?_⟩
  apply Prod.ext
  · change criticalProductQuotient a s (ψ x.1) =
      Multiplicative.ofAdd (ρ (Multiplicative.toAdd (criticalProductQuotient a s x.1)))
    rw [← hψ]
    rfl
  · rfl

/-- The weight of an invariant image. -/
def tailInvariantImageWeight [Finite T]
    (Y : Subgroup (Multiplicative (Fin (criticalProductRank a s) → ZMod 2) × T)) : ℝ :=
  if TailGraphInvariant T ρ Y then terminalOriginalImageWeight a s T Y else 0

include hψ in
/-- The invariant actual subgroups number at most the image weights of the invariant graphs. -/
theorem tailInvariantSubgroups_card_le [Finite T] :
    (Nat.card {H : TerminalActualSubgroups a s T // TailInvariant a s T ψ H.1} : ℝ) ≤
      ∑ U : Submodule (ZMod 2) (Fin (criticalProductRank a s) → ZMod 2),
        ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin (criticalProductRank a s) → ZMod 2) ⧸ U,
          tailInvariantImageWeight a s T ρ (terminalLinearQuotientGraph U f) := by
  haveI (U : Submodule (ZMod 2) (Fin (criticalProductRank a s) → ZMod 2)) :
      Finite ((Fin (criticalProductRank a s) → ZMod 2) ⧸ U) :=
    Finite.of_surjective U.mkQ U.mkQ_surjective
  let X := {H : TerminalActualSubgroups a s T // TailInvariant a s T ψ H.1}
  let F : X → TerminalFullImages (V := Fin (criticalProductRank a s) → ZMod 2) (T := T) :=
    fun H ↦ terminalActualImage a s T H.1
  have he : (Nat.card X : ℝ) =
      ∑ Y : TerminalFullImages (V := Fin (criticalProductRank a s) → ZMod 2) (T := T),
        (Nat.card {H : X // F H = Y} : ℝ) := by
    have hn := (Nat.card_congr (Equiv.sigmaFiberEquiv F)).symm
    rw [Nat.card_sigma] at hn
    exact_mod_cast hn
  have hle : ∀ Y : TerminalFullImages (V := Fin (criticalProductRank a s) → ZMod 2) (T := T),
      (Nat.card {H : X // F H = Y} : ℝ) ≤ tailInvariantImageWeight a s T ρ Y.1 := by
    intro Y
    unfold tailInvariantImageWeight
    by_cases hY : TailGraphInvariant T ρ Y.1
    · rw [if_pos hY]
      unfold terminalOriginalImageWeight
      split_ifs with hfull
      · let encode : {H : X // F H = Y} →
            {H : Subgroup (CriticalProductGroup a s × T) //
              H.map (terminalProductImageMap (T := T) (criticalProductQuotient a s)) = Y.1} :=
          fun H ↦ ⟨H.1.1.1, congrArg Subtype.val H.2⟩
        have hi : Function.Injective encode := by
          intro H H' h
          have h' := congrArg Subtype.val h
          exact Subtype.ext (Subtype.ext (Subtype.ext h'))
        exact_mod_cast Nat.card_le_card_of_injective encode hi
      · haveI : IsEmpty {H : X // F H = Y} := ⟨by
          intro H
          apply hfull
          rw [← congrArg Subtype.val H.2]
          exact terminalActualImage_full a s T H.1.1⟩
        simp
    · rw [if_neg hY]
      haveI : IsEmpty {H : X // F H = Y} := ⟨by
        intro H
        apply hY
        rw [← congrArg Subtype.val H.2]
        exact tailImage_invariant a s T ψ ρ hψ H.1.2⟩
      simp
  rw [he]
  calc
    _ ≤ ∑ Y : TerminalFullImages (V := Fin (criticalProductRank a s) → ZMod 2) (T := T),
        tailInvariantImageWeight a s T ρ Y.1 :=
      Finset.sum_le_sum fun Y _ ↦ hle Y
    _ = ∑ z : (Σ U : Submodule (ZMod 2) (Fin (criticalProductRank a s) → ZMod 2),
        BinaryAbelianization T →ₗ[ZMod 2] (Fin (criticalProductRank a s) → ZMod 2) ⧸ U),
          tailInvariantImageWeight a s T ρ (terminalLinearQuotientGraph z.1 z.2) :=
      (Fintype.sum_equiv (terminalGraphLinearClassification
        (V := Fin (criticalProductRank a s) → ZMod 2) (T := T)).symm _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_sigma _

end Invariance

section Records

/-- A sum over the graphs, written over the ordered records of each rank. -/
theorem sum_graphs_eq_records [Finite T]
    (w : Subgroup (Multiplicative (Fin (criticalProductRank a s) → ZMod 2) × T) → ℝ) :
    (∑ U : Submodule (ZMod 2) (Fin (criticalProductRank a s) → ZMod 2),
      ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin (criticalProductRank a s) → ZMod 2) ⧸ U,
        w (terminalLinearQuotientGraph U f)) =
      ∑ u ∈ Finset.range (criticalProductRank a s + 1),
        (∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a s) → ZMod 2) u,
          w (terminalRawRecordGroupMap u p.1).range) /
          (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by
  haveI (U : Submodule (ZMod 2) (Fin (criticalProductRank a s) → ZMod 2)) :
      Finite ((Fin (criticalProductRank a s) → ZMod 2) ⧸ U) :=
    Finite.of_surjective U.mkQ U.mkQ_surjective
  rw [binary_subspace_sum_by_rank]
  simp only [Module.finrank_pi, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro u _
  have hd : (0 : ℝ) < (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by
    exact_mod_cast terminalRecordDivisor_pos u (binaryCharacterRank T)
  rw [terminalRankRecords_weight_sum (V := Fin (criticalProductRank a s) → ZMod 2) (T := T) u w,
    mul_div_cancel_left₀ _ hd.ne']

/-- The weight of an ordered record from the relation subspaces of dimension above `q/256`. -/
def tailSmallRecordWeight (u q : ℕ)
    (p : ((Fin u → ZMod 2) × BinaryAbelianization T) →ₗ[ZMod 2]
      (Fin (criticalProductRank a s) → ZMod 2)) : ℝ :=
  if ∀ i, Function.Surjective (fun x => (terminalRecordPhysicalMap a s u T p x).2 i) then
    ∑ B : Submodule (ZMod 2) (ι → ZMod 2),
      if B ≤ terminalCriticalRecordAnnihilator a s (terminalExteriorMap T)
          (terminalRecordPhysicalMap a s u T p) ∧ q < 256 * finrank (ZMod 2) B then
        (2 : ℝ) ^ ((u + binaryCharacterRank T) * finrank (ZMod 2) B) else 0
  else 0

theorem tailSmallRecordWeight_nonneg (u q : ℕ) (p) : 0 ≤ tailSmallRecordWeight a s T u q p := by
  unfold tailSmallRecordWeight
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  · exact le_rfl

/-- The small relation weights of all ordered records, divided by the record divisor. -/
def tailSmallSum [Finite T] (q : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (criticalProductRank a s + 1),
    (∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
        (V := Fin (criticalProductRank a s) → ZMod 2) u,
      tailSmallRecordWeight a s T u q p.1) /
      (terminalRecordDivisor u (binaryCharacterRank T) : ℝ)

theorem tailSmallSum_nonneg [Finite T] (q : ℕ) : 0 ≤ tailSmallSum a s T q :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ tailSmallRecordWeight_nonneg a s T _ _ _) (Nat.cast_nonneg _)

/-- On one record, the weight of an invariant image is at most the large relations of the
invariant images plus the small relation weight. -/
theorem tailRecordWeight_le [Finite T] (u q : ℕ) (hu : u ≤ criticalProductRank a s) (P : Prop)
    (p : TerminalOrderedMaps (A := BinaryAbelianization T)
      (V := Fin (criticalProductRank a s) → ZMod 2) u) :
    (if P then terminalOriginalImageWeight a s T (terminalRawRecordGroupMap u p.1).range else 0) ≤
      tailLargeRelations ι (criticalProductRank a s + binaryCharacterRank T) q *
          (if P then (1 : ℝ) else 0) +
        tailSmallRecordWeight a s T u q p.1 := by
  have hL := tailLargeRelations_nonneg ι (criticalProductRank a s + binaryCharacterRank T) q
  have hS := tailSmallRecordWeight_nonneg a s T u q p.1
  by_cases hP : P
  · rw [if_pos hP, if_pos hP, mul_one, terminalOriginalImageWeight_record]
    unfold tailSmallRecordWeight
    split_ifs with hfull
    · unfold terminalCriticalMapWeight tailLargeRelations
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro B _
      by_cases hq : 256 * finrank (ZMod 2) B ≤ q
      · have hq' : ¬ q < 256 * finrank (ZMod 2) B := not_lt.mpr hq
        rw [if_pos hq]
        simp only [hq', and_false, if_false, add_zero]
        split_ifs
        · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
        · positivity
      · have hq' : q < 256 * finrank (ZMod 2) B := not_le.mp hq
        rw [if_neg hq, zero_add]
        simp only [hq', and_true, le_refl]
    · simpa using hL
  · rw [if_neg hP, if_neg hP, mul_zero, zero_add]
    exact hS

variable (ψ : CriticalProductGroup a s →* CriticalProductGroup a s)
  (ρ : (Fin (criticalProductRank a s) → ZMod 2) →ₗ[ZMod 2] (Fin (criticalProductRank a s) → ZMod 2))
  (hψ : ∀ g, Multiplicative.toAdd (criticalProductQuotient a s (ψ g)) =
    ρ (Multiplicative.toAdd (criticalProductQuotient a s g)))

include hψ in
/-- The invariant actual subgroups of one symmetry: the large relations of the invariant
subspaces of `ρ × 1`, plus the small relation weights of all ordered records. -/
theorem tailInvariantSubgroups_card_le_split [Finite T] (q : ℕ) :
    (Nat.card {H : TerminalActualSubgroups a s T // TailInvariant a s T ψ H.1} : ℝ) ≤
      tailLargeRelations ι (criticalProductRank a s + binaryCharacterRank T) q *
          Nat.card (InvariantSubspaces (ρ.prodMap (LinearMap.id :
            BinaryAbelianization T →ₗ[ZMod 2] BinaryAbelianization T))) +
        tailSmallSum a s T q := by
  set L := tailLargeRelations ι (criticalProductRank a s + binaryCharacterRank T) q
  have hL : 0 ≤ L := tailLargeRelations_nonneg _ _ _
  let ind : Subgroup (Multiplicative (Fin (criticalProductRank a s) → ZMod 2) × T) → ℝ :=
    fun Y ↦ if TailGraphInvariant T ρ Y then (1 : ℝ) else 0
  have h1 := tailInvariantSubgroups_card_le a s T ψ ρ hψ
  rw [sum_graphs_eq_records a s T (tailInvariantImageWeight a s T ρ)] at h1
  have hind := sum_graphs_eq_records a s T (fun Y ↦ L * ind Y)
  have hinv := sum_invariantTailGraphs_le (T := T) ρ
  refine h1.trans ?_
  calc
    _ ≤ ∑ u ∈ Finset.range (criticalProductRank a s + 1),
        (∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a s) → ZMod 2) u,
          (L * ind (terminalRawRecordGroupMap u p.1).range +
            tailSmallRecordWeight a s T u q p.1)) /
          (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      have hd : (0 : ℝ) ≤ (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by positivity
      apply div_le_div_of_nonneg_right _ hd
      apply Finset.sum_le_sum
      intro p _
      exact tailRecordWeight_le a s T u q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))
        (TailGraphInvariant T ρ (terminalRawRecordGroupMap u p.1).range) p
    _ = (∑ U : Submodule (ZMod 2) (Fin (criticalProductRank a s) → ZMod 2),
          ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin (criticalProductRank a s) → ZMod 2) ⧸ U,
            L * ind (terminalLinearQuotientGraph U f)) +
        ∑ u ∈ Finset.range (criticalProductRank a s + 1),
          (∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
              (V := Fin (criticalProductRank a s) → ZMod 2) u,
            tailSmallRecordWeight a s T u q p.1) /
            (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by
      rw [hind, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_add_distrib, add_div]
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      have hsum : (∑ U : Submodule (ZMod 2) (Fin (criticalProductRank a s) → ZMod 2),
          ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin (criticalProductRank a s) → ZMod 2) ⧸ U,
            L * ind (terminalLinearQuotientGraph U f)) =
          L * ∑ U : Submodule (ZMod 2) (Fin (criticalProductRank a s) → ZMod 2),
            ∑ f : BinaryAbelianization T →ₗ[ZMod 2] (Fin (criticalProductRank a s) → ZMod 2) ⧸ U,
              ind (terminalLinearQuotientGraph U f) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun U _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hsum]
      apply mul_le_mul_of_nonneg_left _ hL
      refine le_trans (le_of_eq ?_) hinv
      apply Finset.sum_congr rfl
      intro U _
      apply Finset.sum_congr rfl
      intro f _
      show (if TailGraphInvariant T ρ (terminalLinearQuotientGraph U f) then (1 : ℝ) else 0) = _
      unfold TailGraphInvariant
      split_ifs <;> first | rfl | contradiction

end Records

section Small

/-- Over a family of supports `q i`, the small relation weights of one record are at most `K`
times its scaled weight, when fewer than `K X^n` members have support below `n` and
`X^{256} ≤ 2^k`. -/
theorem sum_tailSmallRecordWeight_le {κ : Type*} [Fintype κ] (u k : ℕ) (q : κ → ℕ) {K X : ℝ}
    (hX : 0 ≤ X) (hXk : X ^ 256 ≤ (2 : ℝ) ^ k)
    (hK : ∀ n, (∑ i, if q i < n then (1 : ℝ) else 0) ≤ K * X ^ n)
    (p : ((Fin u → ZMod 2) × BinaryAbelianization T) →ₗ[ZMod 2]
      (Fin (criticalProductRank a s) → ZMod 2)) :
    ∑ i, tailSmallRecordWeight a s T u (q i) p ≤ K * terminalScaledOrderedWeight a s u k T p := by
  have hK0 : 0 ≤ K := by
    have h := hK 0
    simp only [Nat.not_lt_zero, if_false, Finset.sum_const_zero, pow_zero, mul_one] at h
    exact h
  rw [terminalScaledOrderedWeight_eq]
  unfold tailSmallRecordWeight
  split_ifs with hfull
  · unfold terminalScaledMapWeight
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B _
    set b := finrank (ZMod 2) B
    by_cases hB : B ≤ terminalCriticalRecordAnnihilator a s (terminalExteriorMap T)
        (terminalRecordPhysicalMap a s u T p)
    · rw [if_pos hB]
      simp only [hB, true_and]
      have hc : (0 : ℝ) ≤ (2 : ℝ) ^ ((u + binaryCharacterRank T) * b) := by positivity
      have hpow : X ^ (256 * b) ≤ (2 : ℝ) ^ (k * b) := by
        rw [pow_mul, pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg hX _) hXk b
      calc
        _ = (2 : ℝ) ^ ((u + binaryCharacterRank T) * b) *
            ∑ i, (if q i < 256 * b then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> simp
        _ ≤ (2 : ℝ) ^ ((u + binaryCharacterRank T) * b) * (K * X ^ (256 * b)) :=
          mul_le_mul_of_nonneg_left (hK _) hc
        _ ≤ (2 : ℝ) ^ ((u + binaryCharacterRank T) * b) * (K * (2 : ℝ) ^ (k * b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hK0) hc
        _ = _ := by ring
    · rw [if_neg hB, mul_zero]
      simp [hB]
  · simp

/-- The small relation weights over a family of supports, summed over the ordered records with
the record divisor, are at most `K` times the terminal double sum with `τ + k` in place of
`τ`. -/
theorem sum_tailSmall_le [Finite T] {κ : Type*} [Fintype κ] (k : ℕ) (q : κ → ℕ) {K X : ℝ}
    (hX : 0 ≤ X) (hXk : X ^ 256 ≤ (2 : ℝ) ^ k)
    (hK : ∀ n, (∑ i, if q i < n then (1 : ℝ) else 0) ≤ K * X ^ n) :
    ∑ i, tailSmallSum a s T (q i) ≤
      K * terminalGaussianDoubleSum (criticalProductRank a s) (Fintype.card ι)
        (binaryCharacterRank T)
        (Module.finrank (ZMod 2) (terminalRestrictedInflationKernel T) + k) := by
  have hK0 : 0 ≤ K := by
    have h := hK 0
    simp only [Nat.not_lt_zero, if_false, Finset.sum_const_zero, pow_zero, mul_one] at h
    exact h
  unfold tailSmallSum
  rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ Finset.range (criticalProductRank a s + 1),
        (∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a s) → ZMod 2) u,
          ∑ i, tailSmallRecordWeight a s T u (q i) p.1) /
          (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ ∑ u ∈ Finset.range (criticalProductRank a s + 1),
        (∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a s) → ZMod 2) u,
          K * terminalScaledOrderedWeight a s u k T p.1) /
          (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by
      apply Finset.sum_le_sum
      intro u _
      have hd : (0 : ℝ) ≤ (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by positivity
      apply div_le_div_of_nonneg_right _ hd
      exact Finset.sum_le_sum fun p _ ↦ sum_tailSmallRecordWeight_le a s T u k q hX hXk hK p.1
    _ = K * ∑ u ∈ Finset.range (criticalProductRank a s + 1),
        (∑ p : TerminalOrderedMaps (A := BinaryAbelianization T)
            (V := Fin (criticalProductRank a s) → ZMod 2) u,
          terminalScaledOrderedWeight a s u k T p.1) /
          (terminalRecordDivisor u (binaryCharacterRank T) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_terminalScaledOrderedWeight_le a s k T) hK0

end Small

end SymmetricSubgroupAsymptotics
