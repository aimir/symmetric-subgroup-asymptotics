import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueLMMActualFamilyTails
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGTransitiveSubquadraticCount
import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueWeakGeneratorBudget
import SymmetricSubgroupAsymptotics.Assembly.NativeExtendedCatalogueFiniteSimpleBudgets

/-! Internal actual-classifier LMM assembly on the unchanged actual full-
component families and literal familyMaximum. The independent coarse theorem
supplies only the top generator budget. Primitive census, finite chief trace,
large-local envelopes, bounded-local thresholds, literal labelled cover and
half-degree count recurrence are composed here; no count input is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGUniformPrimitiveWreathFamilyCount
open _root_.SymmetricSubgroupAsymptotics.CFSGUniformPrimitiveWreathFamilyCount
open ActualFullWreathFamily

local instance subgroupFinite {G : Type} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective

local instance primitiveLocalFintype (r : ℕ) : Fintype (PrimitiveLocal r) := Fintype.ofFinite _
local instance transitiveTopFintype (t : ℕ) : Fintype (TransitiveTop t) := Fintype.ofFinite _

theorem uniform_family_count (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r t : ℕ, 2 ≤ r → 2 ≤ t → N ≤ r*t →
      ∀ R : Subgroup (Equiv.Perm (Fin r)), MulAction.IsPreprimitive R (Fin r) →
      ∀ Q : Subgroup (Equiv.Perm (Fin t)), MulAction.IsPretransitive Q (Fin t) →
      (Nat.card (Family R Q (Fin t)) : ℝ) ≤ (2 : ℝ)^(ε*((r*t : ℕ) : ℝ)^2) := by
  obtain ⟨R₀,hR₀⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualPrimitiveWreathLargeLocal.uniform_large_local remaining hclass ε hε
  let Rbound := max 2 R₀
  obtain ⟨T₀,hT₀⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.ActualFullWreathFiniteLocalMenuSubquadratic.bounded_permutation_locals
    remaining hclass Rbound ε hε
  let Tbound := max 2 T₀
  refine ⟨Rbound*Tbound,?_⟩
  intro r t hr ht hn R hR Q hQ
  by_cases hlocal : Rbound ≤ r
  · letI : MulAction.IsPreprimitive R (Fin r) := hR
    letI : Nontrivial (Fin r) := Finite.one_lt_card_iff_nontrivial.mp
      (by simpa only [Nat.card_fin] using! (show 1 < r by omega))
    have hrlarge : R₀ ≤ Nat.card (Fin r) := by
      simpa only [Nat.card_fin] using! (le_max_right 2 R₀).trans hlocal
    have hrlarge2 : 2 ≤ Nat.card (Fin r) := by simpa only [Nat.card_fin] using! hr
    simpa only [Nat.card_fin] using!
      hR₀ (R := R) (X := Fin r) hrlarge hrlarge2 t ht Q hQ
  · have hsmall : r < Rbound := Nat.lt_of_not_ge hlocal
    have htop : Tbound ≤ t := by
      by_contra hsmallT
      have hh : r*t < Rbound*Tbound :=
        (Nat.mul_lt_mul_of_pos_right hsmall (by omega : 0 < t)).trans
          (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hsmallT)
            (by have hh := le_max_left 2 R₀; omega : 0 < Rbound))
      omega
    letI : MulAction.IsPretransitive Q (Fin t) := hQ
    have htlarge : T₀ ≤ Nat.card (Fin t) := by
      simpa only [Nat.card_fin] using! (le_max_right 2 T₀).trans htop
    have hh := hT₀ r hsmall.le R Q (Fin t) htlarge
    have hh' : (Nat.card (Family R Q (Fin t)) : ℝ) ≤ (2 : ℝ)^(ε*(t : ℝ)^2) := by
      simpa only [Nat.card_fin] using! hh
    have hexp : (t : ℝ)^2 ≤ ((r*t : ℕ) : ℝ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.le_mul_of_pos_left t (by omega : 0 < r)) 2
    exact hh'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hexp hε.le))

private theorem cast_sup_le {J : Type} [DecidableEq J] (s : Finset J) (f : J → ℕ)
    (M : ℝ) (hM : 0 ≤ M) :
    (∀ j ∈ s,(f j : ℝ) ≤ M) → ((s.sup f : ℕ) : ℝ) ≤ M := by
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sup_empty,Nat.bot_eq_zero,Nat.cast_zero] using! hM
  | @insert j s hj ih =>
      intro h
      rw [Finset.sup_insert]
      change ((max (f j) (s.sup f) : ℕ) : ℝ) ≤ M
      rw [Nat.cast_max]
      exact max_le (h j (Finset.mem_insert_self _ _))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem familyMaximum_uniform (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r t : ℕ, 2 ≤ r → 2 ≤ t → N ≤ r*t →
      (familyMaximum r t : ℝ) ≤ (2 : ℝ)^(ε*((r*t : ℕ) : ℝ)^2) := by
  obtain ⟨N,hN⟩ := uniform_family_count remaining hclass ε hε
  refine ⟨N,?_⟩
  intro r t hr ht hn
  have hpositive : (0 : ℝ) ≤ (2 : ℝ)^(ε*((r*t : ℕ) : ℝ)^2) := by positivity
  have hone : (1 : ℝ) ≤ (2 : ℝ)^(ε*((r*t : ℕ) : ℝ)^2) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hε.le (sq_nonneg _))
  unfold familyMaximum
  rw [Nat.cast_max,Nat.cast_one]
  refine max_le hone (cast_sup_le Finset.univ
    (fun R : PrimitiveLocal r => Finset.univ.sup
      (fun Q : TransitiveTop t => Nat.card (Family R.val Q.val (Fin t)))) _ hpositive ?_)
  intro R _
  apply cast_sup_le Finset.univ
    (fun Q : TransitiveTop t => Nat.card (Family R.val Q.val (Fin t))) _ hpositive
  intro Q _
  exact hN r t hr ht hn R.val R.property Q.val Q.property
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGUniformPrimitiveWreathFamilyCount

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGTransitiveSubquadraticCount
open _root_.SymmetricSubgroupAsymptotics.CFSGTransitiveSubquadraticCount
open LabelledTransitiveBlockCode LabelledTransitiveBlockCodeCardinality
open _root_.SymmetricSubgroupAsymptotics.CFSGUniformPrimitiveWreathFamilyCount LMMRectangularCountAssembly

local instance subgroupFinite {G : Type} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
local instance labelledFintype (n : ℕ) : Fintype (LabelledTransitiveSubgroup n) := Fintype.ofFinite _

private theorem frame_factorial_budget (A n : ℕ) (hn : 2 ≤ n) :
    (n+1)^2*n.factorial^(A*(Nat.log 2 n+2)^2)*n.factorial ≤
      n.factorial^((A+2)*(Nat.log 2 n+2)^2) := by
  have hsquareN : n+1 ≤ n^2 := by
    have hh := Nat.mul_le_mul_right n hn
    nlinarith only [hn,hh]
  have hsucc : n+1 ≤ n.factorial^2 :=
    hsquareN.trans (Nat.pow_le_pow_left (Nat.self_le_factorial n) 2)
  have hpoly : (n+1)^2 ≤ n.factorial^4 := by
    calc
      _ ≤ (n.factorial^2)^2 := Nat.pow_le_pow_left hsucc 2
      _ = _ := by rw [←pow_mul]
  have hsquare : 4 ≤ (Nat.log 2 n+2)^2 := by
    have hh := Nat.pow_le_pow_left (show 2 ≤ Nat.log 2 n+2 by omega) 2
    simpa only [show (2 : ℕ)^2=4 by decide] using! hh
  have hexp : 4+A*(Nat.log 2 n+2)^2+1 ≤ (A+2)*(Nat.log 2 n+2)^2 := by
    nlinarith only [hsquare]
  calc
    _ ≤ n.factorial^4*n.factorial^(A*(Nat.log 2 n+2)^2)*n.factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpoly)
    _ = n.factorial^(4+A*(Nat.log 2 n+2)^2+1) := by simp only [pow_add,pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (Nat.factorial_pos n) hexp

theorem exists_actual_recurrence (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    ∃ A : ℕ,∀ n : ℕ,2 ≤ n → Nat.card (LabelledTransitiveSubgroup n) ≤
      nodeWeight A familyMaximum n *
        (1+∑ k ∈ Finset.range (n/2+1),Nat.card (LabelledTransitiveSubgroup k)) := by
  obtain ⟨A,hA⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGPrimitiveSubquadraticCount.exists_uniform_count_budget remaining hclass
  refine ⟨A+2,?_⟩
  intro n hn
  let P := n.factorial^(A*(Nat.log 2 n+2)^2)
  let P' := n.factorial^((A+2)*(Nat.log 2 n+2)^2)
  let D := 1+∑ r ∈ Finset.range (n+1),degreeTerm familyMaximum n r
  let S := ∑ k ∈ Finset.range (n/2+1),Nat.card (LabelledTransitiveSubgroup k)
  have hP (r : Width n) : Nat.card (Primitive r.val.val) ≤ P := by
    have hrn : r.val.val ≤ n := by have hh := r.val.isLt; omega
    have hfac := Nat.factorial_le hrn
    have hlog : Nat.log 2 r.val.val ≤ Nat.log 2 n := Nat.log_mono_right hrn
    have hexp : A*(Nat.log 2 r.val.val+2)^2 ≤ A*(Nat.log 2 n+2)^2 :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right hlog 2) 2)
    exact (hA r.val.val r.property).trans
      ((Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right (Nat.factorial_pos n) hexp))
  have hB (r t : Width n) (hprod : r.val.val*t.val.val=n)
      (R : Primitive r.val.val) (Q : Transitive t.val.val) :
      Nat.card (ActualFullWreathFamily.Family R.val Q.val (Fin t.val.val)) ≤ D := by
    have hrpos : 0 < r.val.val := by have hh := r.property; omega
    have hdiv : n/r.val.val=t.val.val := by
      calc
        n/r.val.val = (r.val.val*t.val.val)/r.val.val :=
          congrArg (fun z : ℕ => z/r.val.val) hprod.symm
        _ = t.val.val := Nat.mul_div_cancel_left t.val.val hrpos
    have hcond : 2 ≤ r.val.val ∧ 2 ≤ n/r.val.val ∧
        r.val.val*(n/r.val.val)=n := by
      refine ⟨r.property,?_,?_⟩
      · simpa only [hdiv] using! t.property
      · simpa only [hdiv] using! hprod
    have hterm : degreeTerm familyMaximum n r.val.val = familyMaximum r.val.val t.val.val := by
      dsimp only [degreeTerm]
      exact (if_pos hcond).trans (congrArg (familyMaximum r.val.val) hdiv)
    have hsingle : familyMaximum r.val.val t.val.val ≤
        ∑ i ∈ Finset.range (n+1),degreeTerm familyMaximum n i := by
      have hh := Finset.single_le_sum (s := Finset.range (n+1))
        (f := degreeTerm familyMaximum n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr r.val.isLt)
      simpa only [hterm] using! hh
    exact (family_card_le_maximum R.val R.property Q.val Q.property).trans
      (hsingle.trans (by dsimp only [D]; omega))
  have hprimitive : Nat.card (Primitive n) ≤ P := hA n hn
  have hblocks := card_blockCode_le n P D hP hB
  have hcode := LabelledTransitiveBlockCode.card_transitive_le hn
  have hsource : Nat.card (LabelledTransitiveSubgroup n) ≤
      P+((n+1)^2*P*n.factorial*D)*S :=
    hcode.trans (Nat.add_le_add hprimitive hblocks)
  have hD : 1 ≤ D := by dsimp only [D]; omega
  have hprimPower : P ≤ P' := Nat.pow_le_pow_right (Nat.factorial_pos n)
    (Nat.mul_le_mul_right ((Nat.log 2 n+2)^2) (by omega : A ≤ A+2))
  have hprimWeight : P ≤ P'*D := hprimPower.trans
    (Nat.le_mul_of_pos_right P' (by omega : 0 < D))
  have hframe : (n+1)^2*P*n.factorial*D ≤ P'*D :=
    Nat.mul_le_mul_right D (frame_factorial_budget A n hn)
  calc
    Nat.card (LabelledTransitiveSubgroup n) ≤ P+((n+1)^2*P*n.factorial*D)*S := hsource
    _ ≤ P'*D+(P'*D)*S := Nat.add_le_add hprimWeight (Nat.mul_le_mul_right S hframe)
    _ = nodeWeight (A+2) familyMaximum n*(1+S) := by
      dsimp only [nodeWeight,P',D]
      ring

theorem labelled_transitive_subquadratic (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    SubquadraticMenuIndexCount LabelledTransitiveSubgroup := by
  obtain ⟨A,hA⟩ := exists_actual_recurrence remaining hclass
  exact subquadratic_of_labelled_cover A familyMaximum (_root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGUniformPrimitiveWreathFamilyCount.familyMaximum_uniform remaining hclass) hA

theorem transitiveCountInput_proved (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    LucchiniMenegazzoMorigiTransitiveCountInput := labelled_transitive_subquadratic remaining hclass
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGTransitiveSubquadraticCount

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM

/-- The actual labelled count, with no count/census/family/rank input. -/
theorem transitiveCountInput_proved (remaining : NativeExtendedCatalogueLMMNumericalCallback)
    (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    LucchiniMenegazzoMorigiTransitiveCountInput :=
  CFSGTransitiveSubquadraticCount.transitiveCountInput_proved remaining hclass

end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM
