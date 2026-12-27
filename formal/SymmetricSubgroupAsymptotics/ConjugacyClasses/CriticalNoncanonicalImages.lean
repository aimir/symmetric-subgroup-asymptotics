module

public import SymmetricSubgroupAsymptotics.ConjugacyClasses.CriticalCanonicalClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.NoncanonicalProfileClasses
public import SymmetricSubgroupAsymptotics.ConjugacyClasses.ScaledExceptionalIncidence

@[expose] public section

/-!
# Noncanonical critical subgroups with a given binary image

The binary quotient of the product of the local groups of a critical profile and the binary
quotient of its coordinate group have the same kernel, so a linear isomorphism
`criticalImageEquiv` carries the binary image of a product subgroup to its image in the
coordinate group (`coordinateImage_eq`). Hence the noncanonical full subgroups with binary
image `V` are counted by the nonzero relation subspaces `B` annihilating the transported image,
with weight `2^{dim V dim B}`, and there are none unless the transported image is full
(`card_noncanonicalWithImage_le`).

We split these sums at `dim B = q/256` for a given `q`. The relation subspaces of dimension at
most `q/256` contribute at most `2 (2^{R/128})^q/φ` if `256 ≤ q`, and nothing otherwise
(`criticalImageLifts_large_le`). For the others, take a family of `q_i` with at most `K X^n`
members below `n` for every `n`. Over the family, they contribute at most `K` times the incidences
weighted by `X^{256 dim B}` (`sum_criticalImageLifts_small_le`). Over all subspaces, these weighted
incidences are `O(2^{(a+1)^2/3} G_R 2^{-(c2/2 + v4 + e8)})` once `72 X^{256} ≤ 2^a`
(`sum_criticalSmallWeight_le`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

attribute [local instance] Fintype.ofFinite

local instance criticalNoncanonicalImagesPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

open Module

section Transfer

variable {G A B : Type*} [Group G] [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B]
  [Module (ZMod 2) B]

/-- If the kernel of `q₁` lies in that of `q₂`, then `q₂` is constant on the fibres of `q₁`. -/
theorem transfer_congr (q₁ : G →* Multiplicative A) (q₂ : G →* Multiplicative B)
    (h : ∀ g, q₁ g = 1 → q₂ g = 1) {g g' : G} (hgg : q₁ g = q₁ g') : q₂ g = q₂ g' := by
  have h1 : q₁ (g * g'⁻¹) = 1 := by simp [hgg]
  simpa [mul_inv_eq_one] using h _ h1

/-- The linear map from the target of `q₁` to that of `q₂`, when the kernel of `q₁` lies in that
of `q₂`. -/
def transferLinear (q₁ : G →* Multiplicative A) (hq₁ : Function.Surjective q₁)
    (q₂ : G →* Multiplicative B) (h : ∀ g, q₁ g = 1 → q₂ g = 1) : A →ₗ[ZMod 2] B :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun a ↦ Multiplicative.toAdd (q₂ (Function.surjInv hq₁ (Multiplicative.ofAdd a)))
      map_zero' := by
        have h0 : q₂ (Function.surjInv hq₁ (Multiplicative.ofAdd (0 : A))) = 1 :=
          h _ ((Function.surjInv_eq hq₁ _).trans ofAdd_zero)
        show Multiplicative.toAdd (q₂ (Function.surjInv hq₁ (Multiplicative.ofAdd (0 : A)))) = 0
        rw [h0, toAdd_one]
      map_add' := fun a b ↦ by
        show Multiplicative.toAdd (q₂ (Function.surjInv hq₁ (Multiplicative.ofAdd (a + b)))) =
          Multiplicative.toAdd (q₂ (Function.surjInv hq₁ (Multiplicative.ofAdd a))) +
            Multiplicative.toAdd (q₂ (Function.surjInv hq₁ (Multiplicative.ofAdd b)))
        rw [← toAdd_mul, ← map_mul q₂]
        refine congrArg Multiplicative.toAdd (transfer_congr q₁ q₂ h ?_)
        rw [map_mul, Function.surjInv_eq hq₁, Function.surjInv_eq hq₁, Function.surjInv_eq hq₁,
          ofAdd_add] }

theorem transferLinear_apply (q₁ : G →* Multiplicative A) (hq₁ : Function.Surjective q₁)
    (q₂ : G →* Multiplicative B) (h : ∀ g, q₁ g = 1 → q₂ g = 1) (g : G) :
    transferLinear q₁ hq₁ q₂ h (Multiplicative.toAdd (q₁ g)) = Multiplicative.toAdd (q₂ g) := by
  show Multiplicative.toAdd
      (q₂ (Function.surjInv hq₁ (Multiplicative.ofAdd (Multiplicative.toAdd (q₁ g))))) = _
  exact congrArg Multiplicative.toAdd
    (transfer_congr q₁ q₂ h ((Function.surjInv_eq hq₁ _).trans (ofAdd_toAdd _)))

/-- Two surjective binary quotients of a group with the same kernel have linearly equivalent
targets. -/
def transferLinearEquiv (q₁ : G →* Multiplicative A) (hq₁ : Function.Surjective q₁)
    (q₂ : G →* Multiplicative B) (hq₂ : Function.Surjective q₂)
    (h : ∀ g, q₁ g = 1 ↔ q₂ g = 1) : A ≃ₗ[ZMod 2] B :=
  LinearEquiv.ofBijective (transferLinear q₁ hq₁ q₂ fun g ↦ (h g).mp)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨g, hg⟩ := hq₁ (Multiplicative.ofAdd a)
      have ha' : a = Multiplicative.toAdd (q₁ g) := by rw [hg]; rfl
      rw [ha', transferLinear_apply] at ha
      have h2 : q₂ g = 1 := Multiplicative.toAdd.injective (ha.trans toAdd_one.symm)
      rw [ha', (h g).mpr h2, toAdd_one],
     by
      intro b
      obtain ⟨g, hg⟩ := hq₂ (Multiplicative.ofAdd b)
      exact ⟨Multiplicative.toAdd (q₁ g), by rw [transferLinear_apply, hg]; rfl⟩⟩

theorem transferLinearEquiv_apply (q₁ : G →* Multiplicative A) (hq₁ : Function.Surjective q₁)
    (q₂ : G →* Multiplicative B) (hq₂ : Function.Surjective q₂)
    (h : ∀ g, q₁ g = 1 ↔ q₂ g = 1) (g : G) :
    transferLinearEquiv q₁ hq₁ q₂ hq₂ h (Multiplicative.toAdd (q₁ g)) =
      Multiplicative.toAdd (q₂ g) :=
  transferLinear_apply q₁ hq₁ q₂ (fun g ↦ (h g).mp) g

end Transfer

/-- The binary quotient of the coordinate group of a critical profile. -/
abbrev criticalProfileQuotient (p : CriticalProfile) :=
  criticalProductQuotient p.abelianRank (criticalProfileNonabelianChoice p)

/-- The chart of the binary quotient space of the coordinate group. -/
abbrev criticalProfileChart (p : CriticalProfile) :=
  criticalProductChart p.abelianRank (criticalProfileNonabelianChoice p)

/-- The quadratic forms of the nonabelian factors of the coordinate group. -/
abbrev criticalProfileForms (p : CriticalProfile) (i : CriticalProfileNonabelianIndex p) :=
  criticalFactorQuadratic (criticalProfileNonabelianChoice p i)

/-- The binary quotient of the coordinate group, on the product of the local groups. -/
def criticalCoordinateQuotient (p : CriticalProfile) :
    OrbitProfileProductGroup p.multiplicity criticalActionSubgroup →*
      Multiplicative (Fin (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p)) →
        ZMod 2) :=
  (criticalProfileQuotient p).comp (criticalProfileProductEquiv p).toMonoidHom

/-- The two binary quotients of the product of the local groups have the same kernel. -/
theorem profileQuotient_eq_one_iff (p : CriticalProfile)
    (y : OrbitProfileProductGroup p.multiplicity criticalActionSubgroup) :
    profileQuotient criticalBinaryQuotients y = 1 ↔ criticalCoordinateQuotient p y = 1 := by
  have hk : criticalCoordinateQuotient p y = 1 ↔
      criticalProfileProductEquiv p y ∈ (criticalProfileQuotient p).ker := by
    rw [MonoidHom.mem_ker]
    rfl
  rw [hk, criticalProfileProductEquiv_mem_kernel_iff]
  constructor
  · intro hy x
    have h := congrFun (congrFun (congrArg Multiplicative.toAdd hy) x.1) x.2
    exact Multiplicative.toAdd.injective h
  · intro hz
    apply Multiplicative.toAdd.injective
    funext i j
    have h := hz ⟨i, j⟩
    have h' : criticalBinaryQuotients.quotient i (y i j) = 1 := h
    change Multiplicative.toAdd (criticalBinaryQuotients.quotient i (y i j)) = 0
    rw [h']
    rfl

theorem criticalCoordinateQuotient_surjective (p : CriticalProfile) :
    Function.Surjective (criticalCoordinateQuotient p) := by
  intro z
  obtain ⟨g, hg⟩ := criticalProductQuotient_surjective p.abelianRank
    (criticalProfileNonabelianChoice p) z
  refine ⟨(criticalProfileProductEquiv p).symm g, ?_⟩
  show criticalProfileQuotient p
    (criticalProfileProductEquiv p ((criticalProfileProductEquiv p).symm g)) = z
  rw [MulEquiv.apply_symm_apply, hg]

/-- The binary quotient space of a critical profile, identified with that of its coordinate
group. -/
def criticalImageEquiv (p : CriticalProfile) :
    ProfileSpace p.multiplicity criticalBinaryQuotients ≃ₗ[ZMod 2]
      (Fin (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p)) → ZMod 2) :=
  transferLinearEquiv (profileQuotient (m := p.multiplicity) criticalBinaryQuotients)
    (profileQuotient_surjective (m := p.multiplicity) criticalBinaryQuotients)
    (criticalCoordinateQuotient p) (criticalCoordinateQuotient_surjective p)
    (profileQuotient_eq_one_iff p)

theorem criticalImageEquiv_apply (p : CriticalProfile)
    (y : OrbitProfileProductGroup p.multiplicity criticalActionSubgroup) :
    criticalImageEquiv p (Multiplicative.toAdd (profileQuotient criticalBinaryQuotients y)) =
      Multiplicative.toAdd (criticalCoordinateQuotient p y) :=
  transferLinearEquiv_apply _ _ _ _ _ y

/-- The image of a product subgroup in the coordinate group is its transported binary image. -/
theorem coordinateImage_eq (p : CriticalProfile)
    (H : Subgroup (OrbitProfileProductGroup p.multiplicity criticalActionSubgroup)) :
    (H.map (criticalProfileProductEquiv p).toMonoidHom).map (criticalProfileQuotient p) =
      ((profileImage criticalBinaryQuotients H).map
        (criticalImageEquiv p).toLinearMap).toAddSubgroup.toSubgroup := by
  ext z
  rw [Subgroup.map_map, Subgroup.mem_map, Multiplicative.mem_toSubgroup,
    Submodule.mem_toAddSubgroup, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (mem_profileImage _ H _).mpr ⟨y, hy, rfl⟩, criticalImageEquiv_apply p y⟩
  · rintro ⟨v, hv, hz⟩
    obtain ⟨y, hy, rfl⟩ := (mem_profileImage _ H v).mp hv
    refine ⟨y, hy, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [← hz]
    exact (criticalImageEquiv_apply p y).symm

/-- The sum over the nonzero relation subspaces `B` annihilating the transported image of `V`,
with dimension in `S`, of `2^{dim V dim B}`; zero unless the transported image is full. -/
def criticalImageLifts (p : CriticalProfile) (S : Set ℕ)
    (V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients)) : ℝ :=
  if FullBinaryQuotientImage (criticalProfileChart p) (V.map (criticalImageEquiv p).toLinearMap)
  then
    ∑ B : {B : Submodule (ZMod 2) (CriticalProfileNonabelianIndex p → ZMod 2) //
      B ≤ quadraticCoordinateAnnihilator (criticalProfileChart p) (criticalProfileForms p)
        (V.map (criticalImageEquiv p).toLinearMap) ∧ B ≠ ⊥},
      if finrank (ZMod 2) B.1 ∈ S then (2 : ℝ) ^ (finrank (ZMod 2) V * finrank (ZMod 2) B.1)
      else 0
  else 0

theorem criticalImageLifts_nonneg (p : CriticalProfile) (S : Set ℕ)
    (V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients)) :
    0 ≤ criticalImageLifts p S V := by
  unfold criticalImageLifts
  split_ifs
  · exact Finset.sum_nonneg fun B _ ↦ by split_ifs <;> positivity
  · exact le_rfl

/-- Splitting the relation dimensions by a set and its complement. -/
theorem criticalImageLifts_univ (p : CriticalProfile) (S : Set ℕ)
    (V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients)) :
    criticalImageLifts p Set.univ V = criticalImageLifts p S V + criticalImageLifts p Sᶜ V := by
  unfold criticalImageLifts
  split_ifs
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B _
    by_cases hB : finrank (ZMod 2) B.1 ∈ S
    · rw [if_pos (Set.mem_univ _), if_pos hB, if_neg (fun h ↦ h hB), add_zero]
    · rw [if_pos (Set.mem_univ _), if_neg hB, if_pos (Set.mem_compl hB), zero_add]
  · rw [add_zero]

/-- The noncanonical full subgroups with binary image `V`. -/
theorem card_noncanonicalWithImage_le (p : CriticalProfile)
    (V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients)) :
    (Nat.card (ProfileNoncanonicalWithImage (m := p.multiplicity) criticalBinaryQuotients V) : ℝ) ≤
      criticalImageLifts p Set.univ V := by
  -- The coordinate subgroup of a noncanonical subgroup with image `V`.
  let F : ProfileNoncanonicalWithImage (m := p.multiplicity) criticalBinaryQuotients V →
      Subgroup (CriticalProfileCoordinateGroup p) :=
    fun K ↦ (criticalModelSubgroupsEquivCoordinates p ⟨K.1.1, K.1.2.1⟩).1
  have hF : ∀ K, F K = (K.1.1.comap (orbitProfileProductAction p.multiplicity
      criticalActionSubgroup)).map (criticalProfileProductEquiv p).toMonoidHom := fun K ↦ rfl
  have himg : ∀ K, (F K).map (criticalProfileQuotient p) =
      (V.map (criticalImageEquiv p).toLinearMap).toAddSubgroup.toSubgroup := by
    intro K
    rw [hF, coordinateImage_eq, K.2]
  have hnc : ∀ K, ¬ (criticalProfileQuotient p).ker ≤ F K := by
    intro K h
    exact K.1.2.2 ((profileCanonical_iff_critical p ⟨K.1.1, K.1.2.1⟩).mpr h)
  have hfull : ∀ _K : ProfileNoncanonicalWithImage (m := p.multiplicity) criticalBinaryQuotients V,
      FullBinaryQuotientImage (criticalProfileChart p)
      (V.map (criticalImageEquiv p).toLinearMap) := by
    intro K
    obtain ⟨U, hU, hUfull⟩ := criticalProduct_full_quotient_image p.abelianRank
      (criticalProfileNonabelianChoice p) (F K)
      (criticalProfileCoordinateFull_nonabelian p (F K)
        (criticalModelSubgroupsEquivCoordinates p ⟨K.1.1, K.1.2.1⟩).2)
    have hUU : U = V.map (criticalImageEquiv p).toLinearMap :=
      (binarySubmoduleSubgroupOrderIso _).injective (hU.symm.trans (himg K))
    rw [← hUU]
    exact hUfull
  unfold criticalImageLifts
  split_ifs with hU'
  · have hinj : Function.Injective (fun K : ProfileNoncanonicalWithImage (m := p.multiplicity)
        criticalBinaryQuotients V ↦ (⟨F K, himg K, hnc K⟩ :
        {H : Subgroup (CriticalProfileCoordinateGroup p) //
          H.map (criticalProfileQuotient p) =
            (V.map (criticalImageEquiv p).toLinearMap).toAddSubgroup.toSubgroup ∧
            ¬ (criticalProfileQuotient p).ker ≤ H})) := by
      intro K₁ K₂ h
      have h1 : F K₁ = F K₂ := by
        have h' := Subtype.ext_iff.mp h
        exact h'
      have h2 := (criticalModelSubgroupsEquivCoordinates p).injective (Subtype.ext h1)
      have h3 : K₁.1.1 = K₂.1.1 := by
        have h' := congrArg Subtype.val h2
        exact h'
      exact Subtype.ext (Subtype.ext h3)
    have hcount := binary_image_noncanonical_lifts_count_quadratic
      (criticalProfileQuotient p)
      (criticalProductQuotient_surjective p.abelianRank (criticalProfileNonabelianChoice p))
      (criticalProductKernelChart p.abelianRank (criticalProfileNonabelianChoice p))
      (criticalProductQuotient_ker_central p.abelianRank (criticalProfileNonabelianChoice p))
      (criticalProfileChart p) (criticalProfileForms p)
      (criticalProduct_square_coordinate p.abelianRank (criticalProfileNonabelianChoice p))
      (V.map (criticalImageEquiv p).toLinearMap)
    rw [LinearEquiv.finrank_map_eq] at hcount
    calc
      (Nat.card (ProfileNoncanonicalWithImage (m := p.multiplicity) criticalBinaryQuotients V) :
          ℝ) ≤ Nat.card {H : Subgroup (CriticalProfileCoordinateGroup p) //
            H.map (criticalProfileQuotient p) =
              (V.map (criticalImageEquiv p).toLinearMap).toAddSubgroup.toSubgroup ∧
              ¬ (criticalProfileQuotient p).ker ≤ H} := by
        exact_mod_cast Nat.card_le_card_of_injective _ hinj
      _ = _ := hcount
      _ = _ := by
        apply Finset.sum_congr rfl
        intro B _
        rw [if_pos (Set.mem_univ _)]
  · haveI : IsEmpty (ProfileNoncanonicalWithImage (m := p.multiplicity)
        criticalBinaryQuotients V) := ⟨fun K ↦ hU' (hfull K)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- A sum of nonnegative terms over a subtype is at most the sum over a larger subtype. -/
theorem sum_subtype_le_of_imp {α : Type*} [Fintype α] {P Q : α → Prop} [Fintype {x // P x}]
    [Fintype {x // Q x}] (h : ∀ x, P x → Q x) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x : {x // P x}, f x.1 ≤ ∑ x : {x // Q x}, f x.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) f,
    ← Finset.sum_subtype (Finset.univ.filter Q) (by simp) f]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact h x hx)
    (fun x _ _ ↦ hf x)

/-- The relation subspaces of dimension at most `q/256`: their number is at most `2^{t b}` in each
dimension `b`, and `2^{(R + t + 1) b} ≤ 2^{R q/128}`. -/
theorem criticalImageLifts_large_le (p : CriticalProfile) (hR : 2 ≤ p.rank) (q : ℕ)
    (V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients)) :
    criticalImageLifts p {b | 256 * b ≤ q} V ≤
      2 * eulerProduct⁻¹ * (if 256 ≤ q then ((2 : ℝ) ^ ((p.rank : ℝ) / 128)) ^ q else 0) := by
  have hφ := euler_positive
  have hZ : 0 ≤ (if 256 ≤ q then ((2 : ℝ) ^ ((p.rank : ℝ) / 128)) ^ q else 0) := by
    split_ifs <;> positivity
  have hVR : finrank (ZMod 2) V ≤ p.rank := by
    rw [← criticalProfileSpace_finrank p]
    exact Submodule.finrank_le V
  have ht : 2 * Fintype.card (CriticalProfileNonabelianIndex p) ≤ p.rank := by
    have h := criticalProfile_product_loss p
    rw [criticalProfile_product_rank] at h
    have h0 : (0 : ℝ) ≤ (p.c2 : ℝ) / 2 + p.v4 + p.e8 := by positivity
    have h1 : (2 * Fintype.card (CriticalProfileNonabelianIndex p) : ℝ) ≤ p.rank := by linarith
    exact_mod_cast h1
  -- Drop the relation condition.
  have hdrop : criticalImageLifts p {b | 256 * b ≤ q} V ≤
      ∑ B : {B : Submodule (ZMod 2) (CriticalProfileNonabelianIndex p → ZMod 2) // B ≠ ⊥},
        (if 256 * finrank (ZMod 2) B.1 ≤ q then (2 : ℝ) ^ (p.rank * finrank (ZMod 2) B.1)
          else 0) := by
    unfold criticalImageLifts
    split_ifs with hfull
    · calc
        _ ≤ ∑ B : {B : Submodule (ZMod 2) (CriticalProfileNonabelianIndex p → ZMod 2) //
              B ≤ quadraticCoordinateAnnihilator (criticalProfileChart p) (criticalProfileForms p)
                (V.map (criticalImageEquiv p).toLinearMap) ∧ B ≠ ⊥},
            (if 256 * finrank (ZMod 2) B.1 ≤ q then (2 : ℝ) ^ (p.rank * finrank (ZMod 2) B.1)
              else 0) := by
          apply Finset.sum_le_sum
          intro B _
          by_cases hB : 256 * finrank (ZMod 2) B.1 ≤ q
          · rw [if_pos (show finrank (ZMod 2) B.1 ∈ {b | 256 * b ≤ q} from hB), if_pos hB]
            exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hVR)
          · rw [if_neg (show finrank (ZMod 2) B.1 ∉ {b | 256 * b ≤ q} from hB), if_neg hB]
        _ ≤ _ := sum_subtype_le_of_imp (fun B hB ↦ hB.2)
          (fun B : Submodule (ZMod 2) (CriticalProfileNonabelianIndex p → ZMod 2) ↦
            if 256 * finrank (ZMod 2) B ≤ q then (2 : ℝ) ^ (p.rank * finrank (ZMod 2) B) else 0)
          (fun B ↦ by split_ifs <;> positivity)
    · exact Finset.sum_nonneg fun B _ ↦ by split_ifs <;> positivity
  refine hdrop.trans ?_
  rw [binary_nonzero_subspace_sum_by_rank (fun B : Submodule (ZMod 2)
    (CriticalProfileNonabelianIndex p → ZMod 2) ↦
      if 256 * finrank (ZMod 2) B ≤ q then (2 : ℝ) ^ (p.rank * finrank (ZMod 2) B) else 0)]
  simp only [Module.finrank_pi]
  set t := Fintype.card (CriticalProfileNonabelianIndex p) with htdef
  calc
    _ = ∑ l ∈ Finset.Icc 1 t, (binaryGaussianCoefficient t l : ℝ) *
        (if 256 * l ≤ q then (2 : ℝ) ^ (p.rank * l) else 0) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.sum_congr rfl (fun (B : {B : Submodule (ZMod 2)
          (CriticalProfileNonabelianIndex p → ZMod 2) // finrank (ZMod 2) B = l}) _ ↦
        show (if 256 * finrank (ZMod 2) B.1 ≤ q then (2 : ℝ) ^ (p.rank * finrank (ZMod 2) B.1)
          else 0) = (if 256 * l ≤ q then (2 : ℝ) ^ (p.rank * l) else 0) by rw [B.2])]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hc := binary_subspace_rank_card (V := CriticalProfileNonabelianIndex p → ZMod 2) l
        (by simpa only [Module.finrank_pi] using (Finset.mem_Icc.mp hl).2)
      simp only [Module.finrank_pi] at hc
      rw [hc]
    _ ≤ ∑ l ∈ Finset.Icc 1 t, eulerProduct⁻¹ * (1 / 2 : ℝ) ^ l *
        (if 256 ≤ q then ((2 : ℝ) ^ ((p.rank : ℝ) / 128)) ^ q else 0) := by
      apply Finset.sum_le_sum
      intro l hl
      have hl1 := (Finset.mem_Icc.mp hl).1
      by_cases h : 256 * l ≤ q
      · have h256 : 256 ≤ q := by omega
        rw [if_pos h, if_pos h256]
        have hG := binaryGaussianCoefficient_le_quadratic t l (Finset.mem_Icc.mp hl).2
        have hL : (2 : ℝ) ^ (l * (t - l)) * (2 : ℝ) ^ (p.rank * l) ≤
            (2 : ℝ) ^ ((t + p.rank) * l) := by
          rw [← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          have : l * (t - l) ≤ l * t := Nat.mul_le_mul_left l (Nat.sub_le t l)
          calc
            l * (t - l) + p.rank * l ≤ l * t + p.rank * l := Nat.add_le_add_right this _
            _ = (t + p.rank) * l := by ring
        have hE : (2 : ℝ) ^ ((t + p.rank) * l) * (2 : ℝ) ^ l ≤
            ((2 : ℝ) ^ ((p.rank : ℝ) / 128)) ^ q := by
          rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ ((p.rank : ℝ) / 128)) q,
            ← Real.rpow_mul (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          have h1 : (2 : ℝ) * t ≤ p.rank := by exact_mod_cast ht
          have h2 : (2 : ℝ) ≤ p.rank := by exact_mod_cast hR
          have h3 : (256 : ℝ) * l ≤ q := by exact_mod_cast h
          have h4 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          have h5 : ((t : ℝ) + p.rank) * l + l ≤ 2 * p.rank * l := by nlinarith
          have h6 : 2 * (p.rank : ℝ) * l ≤ p.rank / 128 * q := by
            nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ p.rank / 128 by positivity)]
          linarith
        have hE' : (2 : ℝ) ^ ((t + p.rank) * l) ≤
            (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ ((p.rank : ℝ) / 128)) ^ q := by
          rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          exact hE
        calc
          (binaryGaussianCoefficient t l : ℝ) * (2 : ℝ) ^ (p.rank * l) ≤
              (eulerProduct⁻¹ * (2 : ℝ) ^ (l * (t - l))) * (2 : ℝ) ^ (p.rank * l) :=
            mul_le_mul_of_nonneg_right hG (by positivity)
          _ = eulerProduct⁻¹ * ((2 : ℝ) ^ (l * (t - l)) * (2 : ℝ) ^ (p.rank * l)) := by ring
          _ ≤ eulerProduct⁻¹ * ((1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ ((p.rank : ℝ) / 128)) ^ q) :=
            mul_le_mul_of_nonneg_left (hL.trans hE') (inv_nonneg.mpr hφ.le)
          _ = _ := by ring
      · rw [if_neg h, mul_zero]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hφ.le) (by positivity)) hZ
    _ = eulerProduct⁻¹ * (if 256 ≤ q then ((2 : ℝ) ^ ((p.rank : ℝ) / 128)) ^ q else 0) *
        ∑ l ∈ Finset.Icc 1 t, (1 / 2 : ℝ) ^ l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ ≤ eulerProduct⁻¹ * (if 256 ≤ q then ((2 : ℝ) ^ ((p.rank : ℝ) / 128)) ^ q else 0) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr hφ.le) hZ)
      calc
        _ ≤ ∑' l : ℕ, (1 / 2 : ℝ) ^ l :=
          summable_geometric_two.sum_le_tsum _ (fun _ _ ↦ by positivity)
        _ = 2 := tsum_geometric_two
    _ = _ := by ring

/-- The weighted incidences of the transported image of `V`, with weight `X^{256 dim B}` on each
relation subspace `B`. -/
def criticalSmallWeight (p : CriticalProfile) (X : ℝ)
    (V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients)) : ℝ :=
  if FullBinaryQuotientImage (criticalProfileChart p) (V.map (criticalImageEquiv p).toLinearMap)
  then
    ∑ B : {B : Submodule (ZMod 2) (CriticalProfileNonabelianIndex p → ZMod 2) //
      B ≤ quadraticCoordinateAnnihilator (criticalProfileChart p) (criticalProfileForms p)
        (V.map (criticalImageEquiv p).toLinearMap) ∧ B ≠ ⊥},
      (X ^ 256) ^ finrank (ZMod 2) B.1 * (2 : ℝ) ^ (finrank (ZMod 2) V * finrank (ZMod 2) B.1)
  else 0

theorem criticalSmallWeight_nonneg (p : CriticalProfile) {X : ℝ} (hX : 0 ≤ X)
    (V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients)) :
    0 ≤ criticalSmallWeight p X V := by
  unfold criticalSmallWeight
  split_ifs
  · exact Finset.sum_nonneg fun B _ ↦ by positivity
  · exact le_rfl

/-- The relation subspaces of dimension above `q_i/256`, summed over a family in which fewer than
`K X^n` members have `q_i < n`. -/
theorem sum_criticalImageLifts_small_le {κ : Type*} [Fintype κ] (p : CriticalProfile)
    (V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients))
    (q : κ → ℕ) (X K : ℝ)
    (hK : ∀ n, (∑ i, if q i < n then (1 : ℝ) else 0) ≤ K * X ^ n) :
    ∑ i, criticalImageLifts p {b | 256 * b ≤ q i}ᶜ V ≤ K * criticalSmallWeight p X V := by
  by_cases hfull : FullBinaryQuotientImage (criticalProfileChart p)
    (V.map (criticalImageEquiv p).toLinearMap)
  · simp only [criticalImageLifts, criticalSmallWeight, if_pos hfull]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B _
    calc
      _ = (∑ i, if q i < 256 * finrank (ZMod 2) B.1 then (1 : ℝ) else 0) *
          (2 : ℝ) ^ (finrank (ZMod 2) V * finrank (ZMod 2) B.1) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : q i < 256 * finrank (ZMod 2) B.1
        · rw [if_pos (show finrank (ZMod 2) B.1 ∈ {b | 256 * b ≤ q i}ᶜ from not_le.mpr h),
            if_pos h, one_mul]
        · rw [if_neg (show finrank (ZMod 2) B.1 ∉ {b | 256 * b ≤ q i}ᶜ from
            fun h' ↦ h (not_le.mp h')), if_neg h, zero_mul]
      _ ≤ (K * X ^ (256 * finrank (ZMod 2) B.1)) *
          (2 : ℝ) ^ (finrank (ZMod 2) V * finrank (ZMod 2) B.1) :=
        mul_le_mul_of_nonneg_right (hK _) (by positivity)
      _ = _ := by rw [pow_mul]; ring
  · simp [criticalImageLifts, criticalSmallWeight, if_neg hfull]

/-- The weighted incidences, summed over all subspaces, are `O(2^{(a+1)^2/3} G_R 2^{-Δ})` when
`72 X^{256} ≤ 2^a`. -/
theorem sum_criticalSmallWeight_le (p : CriticalProfile)
    [Fintype (Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients))]
    (X a : ℝ) (hX : 0 ≤ X) (hXa : 72 * X ^ 256 ≤ (2 : ℝ) ^ a) :
    ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
        criticalSmallWeight p X V ≤
      (4 * (2 : ℝ) ^ ((a + 1) ^ 2 / 3) * halfLatticeGaussianSum / eulerProduct ^ 4) *
        (binaryGaussianSum p.rank : ℝ) * (2 : ℝ) ^ (-((p.c2 : ℝ) / 2 + p.v4 + p.e8)) := by
  have hreindex : ∑ V : Submodule (ZMod 2) (ProfileSpace p.multiplicity criticalBinaryQuotients),
      criticalSmallWeight p X V =
      ∑ U : Submodule (ZMod 2)
          (Fin (criticalProductRank p.abelianRank (criticalProfileNonabelianChoice p)) → ZMod 2),
        (if FullBinaryQuotientImage (criticalProfileChart p) U then
          ∑ B : {B : Submodule (ZMod 2) (CriticalProfileNonabelianIndex p → ZMod 2) //
            B ≤ quadraticCoordinateAnnihilator (criticalProfileChart p) (criticalProfileForms p) U ∧
              B ≠ ⊥},
            (X ^ 256) ^ finrank (ZMod 2) B.val *
              (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B.val) else 0) := by
    refine Fintype.sum_equiv (Submodule.orderIsoMapComap (criticalImageEquiv p)).toEquiv _ _ ?_
    intro V
    show criticalSmallWeight p X V = (if FullBinaryQuotientImage (criticalProfileChart p)
        (V.map (criticalImageEquiv p).toLinearMap) then
      ∑ B : {B : Submodule (ZMod 2) (CriticalProfileNonabelianIndex p → ZMod 2) //
        B ≤ quadraticCoordinateAnnihilator (criticalProfileChart p) (criticalProfileForms p)
          (V.map (criticalImageEquiv p).toLinearMap) ∧ B ≠ ⊥},
        (X ^ 256) ^ finrank (ZMod 2) B.val *
          (2 : ℝ) ^ (finrank (ZMod 2) (V.map (criticalImageEquiv p).toLinearMap) *
            finrank (ZMod 2) B.val) else 0)
    rw [LinearEquiv.finrank_map_eq]
    rfl
  rw [hreindex, scaledQuadraticIncidence_eq_byImage]
  have h := scaledQuadraticIncidence_le (X ^ 256) a (by positivity) hXa (criticalProfileChart p)
    (criticalProfileForms p) (fun i ↦ criticalFactorQuadratic_nonsingular _)
    (fun i ↦ criticalFactorSpace_finrank_ge_two _)
    (fun i ↦ criticalFactorQuadratic_isometry_card_le _)
  have hloss := criticalProfile_product_loss p
  rw [Fintype.card_eq_nat_card] at h hloss
  rw [hloss] at h
  refine h.trans (le_of_eq ?_)
  rw [criticalProfile_product_rank]

end SymmetricSubgroupAsymptotics
