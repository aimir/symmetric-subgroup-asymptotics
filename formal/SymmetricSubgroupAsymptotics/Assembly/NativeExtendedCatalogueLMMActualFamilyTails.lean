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
open scoped Classical BigOperators Topology
open Filter
namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGPrimitiveSubquadraticCount
open _root_.SymmetricSubgroupAsymptotics.CFSGPrimitiveSubquadraticCount
open PrimitiveSocleRawStructure

theorem exists_uniform_rank_budget (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    ∃ A : ℕ, ∀ {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
      [FaithfulSMul G X] [Nontrivial X] [MulAction.IsPreprimitive G X],
      MarkedC4.genRank G ≤ A*(Nat.log 2 (Nat.card X)+2)^2 := by
  obtain ⟨A,hA⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueNonaffinePrimitiveRank.exists_uniform_rank_budget hclass
  refine ⟨A+2,?_⟩
  intro G X _ _ _ _ _ _ hp
  obtain ⟨D | P⟩ := publishedONanScottStructure G X
  · exact (hA D).trans (Nat.mul_le_mul_right _ (by omega))
  · have hr := PrimitiveAffineCoarseOrdinaryTail.genRank_le_log_square_add_one P hp
    have hu := CFSGNonaffinePrimitivePolylogRank.logb_le_natLog_add_one
      (Nat.card X) (Nat.card_pos)
    have hl0 : (0 : ℝ)≤Nat.log 2 (Nat.card X) := by positivity
    have hL0 : 0≤Real.logb 2 (Nat.card X : ℝ) := by
      apply Real.logb_nonneg (by norm_num : (1 : ℝ)<2)
      exact_mod_cast (show 1≤Nat.card X from Nat.card_pos)
    have hs := (sq_le_sq₀ hL0 (by positivity :
      (0 : ℝ)≤(Nat.log 2 (Nat.card X) : ℝ)+1)).mpr hu
    have hA0 : (0 : ℝ)≤A := by positivity
    have hh : (MarkedC4.genRank G : ℝ)≤
        ((A+2 : ℕ) : ℝ)*((Nat.log 2 (Nat.card X)+2 : ℕ) : ℝ)^2 := by
      push_cast
      nlinarith only [hr,hs,hl0,hA0,
        mul_nonneg hA0 (sq_nonneg ((Nat.log 2 (Nat.card X) : ℝ)+2))]
    exact_mod_cast hh

local instance (n : ℕ) : Fintype (Sector n) := Fintype.ofFinite _

theorem exists_uniform_count_budget (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    ∃ A : ℕ, ∀ n : ℕ,2≤n →
      Nat.card (Sector n)≤n.factorial^(A*(Nat.log 2 n+2)^2) := by
  obtain ⟨A,hA⟩ := exists_uniform_rank_budget remaining hclass
  refine ⟨A,?_⟩
  intro n hn
  let B := A*(Nat.log 2 n+2)^2
  have hr : ∀ H : Sector n,MarkedC4.genRank H.val≤B := by
    intro H
    letI := H.property
    letI : Nontrivial (Fin n) := Finite.one_lt_card_iff_nontrivial.mp
      (by simpa only [Nat.card_fin] using! (show 1<n by omega))
    simpa only [Nat.card_fin] using! hA (G := H.val) (X := Fin n)
  let f : Sector n → {H : Subgroup (Equiv.Perm (Fin n)) // MarkedC4.genRank H≤B} :=
    fun H => ⟨H.val,hr H⟩
  have hf : Function.Injective f := by
    intro H K h
    exact Subtype.ext (congrArg
      (fun a : {U : Subgroup (Equiv.Perm (Fin n)) // MarkedC4.genRank U≤B} => a.val) h)
  have hh := (Nat.card_le_card_of_injective f hf).trans
    (FiniteSubgroupSmallOrderCount.card_rank_bounded_subgroups_le
      (G := Equiv.Perm (Fin n)) B)
  simpa only [Nat.card_perm,Nat.card_fin,B] using! hh
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGPrimitiveSubquadraticCount

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.ActualFullWreathFiniteChiefCount
open _root_.SymmetricSubgroupAsymptotics.ActualFullWreathFiniteChiefCount
open PermutationalWreathProduct ActualFullWreathFamily

attribute [instance] LocalGroup.group LocalGroup.finite

theorem exists_uniform_chief_product (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (R : LocalGroup) :
    ∃ c : ℝ,∃ charges : List Charge,1≤c ∧ Trace R charges ∧
      ∀ (Q I : Type) [Group Q] [Finite Q] [Fintype I] [Nonempty I]
        [MulAction Q I] [FaithfulSMul Q I] [MulAction.IsPretransitive Q I],
        2≤Nat.card I → Nat.card (Family R.Carrier Q I)≤
          (charges.map (Charge.multiplier c (Nat.card I))).prod := by
  obtain ⟨c,hc,hbudget⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueWeakGeneratorBudget.exists_uniform_generator_budget remaining hclass
  obtain ⟨charges,htrace⟩ := exists_trace R
  refine ⟨c,charges,hc,htrace,?_⟩
  intro Q I _ _ _ _ _ _ _ hI
  exact card_le_trace_product (Q := Q) (I := I) c hbudget hI htrace
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.ActualFullWreathFiniteChiefCount

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.ActualFullWreathFixedLocalSubquadratic
open _root_.SymmetricSubgroupAsymptotics.ActualFullWreathFixedLocalSubquadratic
open LMMFixedLocalChiefCostNumerics LMMHomogeneousSupportNumerics
open _root_.SymmetricSubgroupAsymptotics.ActualFullWreathFiniteChiefCount ActualFullWreathFamily

local instance autFinite {T : Type} [Group T] [Finite T] : Finite (T ≃* T) :=
  Finite.of_injective (fun f : T ≃* T => (f : T → T)) DFunLike.coe_injective

theorem fixed_local_family_eventually (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (R : LocalGroup)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (Q I : Type) [Group Q] [Finite Q] [Fintype I] [Nonempty I]
      [MulAction Q I] [FaithfulSMul Q I] [MulAction.IsPretransitive Q I],
      2 ≤ Nat.card I → N ≤ Nat.card I →
      (Nat.card (Family R.Carrier Q I) : ℝ) ≤ (2 : ℝ)^(ε*(Nat.card I : ℝ)^2) := by
  obtain ⟨c,charges,hc,htrace,hbound⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.ActualFullWreathFiniteChiefCount.exists_uniform_chief_product remaining hclass R
  obtain ⟨N,hN⟩ := eventually_atTop.mp (trace_product_eventually c (by linarith only [hc]) htrace ε hε)
  refine ⟨N,?_⟩
  intro Q I _ _ _ _ _ _ _ htwo hlarge
  have hh : (Nat.card (Family R.Carrier Q I) : ℝ) ≤
      ((charges.map (Charge.multiplier c (Nat.card I))).prod : ℝ) := by
    exact_mod_cast hbound Q I htwo
  exact hh.trans (hN (Nat.card I) hlarge)


theorem fixed_local_group_subquadratic (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    (R : Type) [Group R] [Finite R] (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ,∀ (Q I : Type) [Group Q] [Fintype I]
      [MulAction Q I] [FaithfulSMul Q I] [MulAction.IsPretransitive Q I],
      N≤Nat.card I →
      (Nat.card (Family R Q I) : ℝ)≤(2 : ℝ)^(ε*(Nat.card I : ℝ)^2) := by
  obtain ⟨N,hN⟩ := fixed_local_family_eventually remaining hclass (ofType R) ε hε
  refine ⟨max 2 N,?_⟩
  intro Q I _ _ _ _ _ hlarge
  have htwo : 2≤Nat.card I := (le_max_left 2 N).trans hlarge
  letI : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp (by omega : 1<Nat.card I)
  letI : Finite Q := Finite.of_injective (MulAction.toPermHom Q I) MulAction.toPerm_injective
  exact hN Q I htwo ((le_max_right 2 N).trans hlarge)
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.ActualFullWreathFixedLocalSubquadratic

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.ActualFullWreathFiniteLocalMenuSubquadratic
open _root_.SymmetricSubgroupAsymptotics.ActualFullWreathFiniteLocalMenuSubquadratic
open ActualFullWreathFamily _root_.SymmetricSubgroupAsymptotics.ActualFullWreathFixedLocalSubquadratic

theorem finite_menu (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification)
    {J : Type} [Fintype J] (R : J → Type) [∀j,Group (R j)] [∀j,Finite (R j)]
    (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ,∀ j : J,∀ (Q I : Type) [Group Q] [Fintype I]
      [MulAction Q I] [FaithfulSMul Q I] [MulAction.IsPretransitive Q I],
      N≤Nat.card I →
      (Nat.card (Family (R j) Q I) : ℝ)≤(2 : ℝ)^(ε*(Nat.card I : ℝ)^2) := by
  choose n hn using (fun j : J => _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.ActualFullWreathFixedLocalSubquadratic.fixed_local_group_subquadratic remaining hclass (R j) ε hε)
  refine ⟨Finset.univ.sup n,?_⟩
  intro j Q I _ _ _ _ _ hI
  exact hn j Q I ((Finset.le_sup (f := n) (Finset.mem_univ j)).trans hI)

local instance subgroupFinite {G : Type} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective

theorem bounded_permutation_locals (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (k : ℕ)
    (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ,∀ r : ℕ,r≤k → ∀ D : Subgroup (Equiv.Perm (Fin r)),
      ∀ (Q I : Type) [Group Q] [Fintype I]
        [MulAction Q I] [FaithfulSMul Q I] [MulAction.IsPretransitive Q I],
        N≤Nat.card I →
        (Nat.card (Family D Q I) : ℝ)≤(2 : ℝ)^(ε*(Nat.card I : ℝ)^2) := by
  letI : Fintype (BoundedLocalIndex k) := Fintype.ofFinite _
  obtain ⟨N,hN⟩ := finite_menu remaining hclass (fun j : BoundedLocalIndex k => j.2) ε hε
  refine ⟨N,?_⟩
  intro r hr D Q I _ _ _ _ _ hI
  let j : BoundedLocalIndex k := ⟨⟨r,Nat.lt_succ_of_le hr⟩,D⟩
  exact hN j Q I hI
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.ActualFullWreathFiniteLocalMenuSubquadratic

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualAffineWreathLargeLocal
open _root_.SymmetricSubgroupAsymptotics.CFSGActualAffineWreathLargeLocal
theorem uniform_large_local (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (ε : ℝ) (hε : 0<ε) :
    ∃ R0 : ℕ, ∀ {R X : Type} [Group R] [Finite R] [Finite X] [MulAction R X]
      [FaithfulSMul R X] (P : PrimitiveAffineProfile R X) (x : X),
      R0≤Nat.card X → 2≤Nat.card X →
      ∀ t : ℕ, 2≤t → ∀ Q : Subgroup (Equiv.Perm (Fin t)),
        MulAction.IsPretransitive Q (Fin t) →
        (Nat.card (ActualFullWreathFamily.Family R Q (Fin t)) : ℝ)≤
          (2 : ℝ)^(ε*((Nat.card X*t : ℕ) : ℝ)^2) := by
  obtain ⟨C,hC,htop⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueWeakGeneratorBudget.exists_uniform_generator_budget remaining hclass
  obtain ⟨R0,hscalar⟩ := LMMAffineWreathEnvelopeNumerics.affineCount_large_local
    4 C (by norm_num) (by linarith) ε hε
  refine ⟨R0,?_⟩
  intro R X _ _ _ _ _ P x hlarge hr t ht Q hQ
  let a := (Nat.log 2 (Nat.card X)+1)^2
  have hL : 1≤Real.logb 2 (Nat.card X : ℝ) := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2)
      (by norm_num : (0 : ℝ)<2) (by exact_mod_cast hr : (2 : ℝ)≤Nat.card X)
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2)] using! hh
  have ha : (a : ℝ)≤4*(Real.logb 2 (Nat.card X : ℝ))^2 := by
    have hh : (Nat.log 2 (Nat.card X) : ℝ)≤Real.logb 2 (Nat.card X : ℝ) := by
      simpa only [Nat.cast_ofNat] using! Real.natLog_le_logb (Nat.card X) 2
    dsimp only [a]
    push_cast
    have hz : (0 : ℝ)≤Nat.log 2 (Nat.card X) := Nat.cast_nonneg _
    have hplus : (Nat.log 2 (Nat.card X) : ℝ)+1≤2*Real.logb 2 (Nat.card X : ℝ) := by linarith
    have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ)≤(Nat.log 2 (Nat.card X) : ℝ)+1) hplus 2
    nlinarith only [hs]
  have hslog : Real.logb 2 (Nat.card R : ℝ)≤a := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2)
      (by exact_mod_cast Nat.card_pos (α := R) : (0 : ℝ)<Nat.card R)
      (show (Nat.card R : ℝ)≤(2 : ℝ)^a by
        exact_mod_cast PrimitiveAffineUniformLocalCharge.card_le_binary_log_square P x)
    simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2),mul_one] using! hh
  have hh := hscalar (Nat.card X) t a (MarkedC4.genRank Q) (Nat.card R)
    hlarge hr ht (Nat.card_pos) ha hslog (by simpa only [mul_div_assoc] using! htop t ht Q hQ)
  have hc : Nat.card (ActualFullWreathFamily.Family R Q (Fin t))≤
      LMMAffineWreathEnvelopeNumerics.affineCount t a (MarkedC4.genRank Q) (Nat.card R) := by
    simpa only [a,Nat.card_fin,LMMAffineWreathEnvelopeNumerics.affineCount,pow_two] using!
      ActualAffineWreathWholeCount.card_family_le (Q := Q) (I := Fin t) P x
  have hcR : (Nat.card (ActualFullWreathFamily.Family R Q (Fin t)) : ℝ)≤
      (LMMAffineWreathEnvelopeNumerics.affineCount t a (MarkedC4.genRank Q) (Nat.card R) : ℝ) := by
    exact_mod_cast hc
  exact hcR.trans hh
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualAffineWreathLargeLocal

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGPrimitiveSocleQuotientFactorLogBudget
open _root_.SymmetricSubgroupAsymptotics.CFSGPrimitiveSocleQuotientFactorLogBudget
open PrimitiveSocleRawStructure CFSGReduction

theorem exists_uniform_budget (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    ∃ B : ℕ, 1≤B ∧ ∀ {R X : Type} [Group R] [Finite R] [Finite X] [MulAction R X]
      (D : NonaffineData R X),
      ((Nat.log 2 (Nat.card (R ⧸ finiteGroupSocle R))+1 : ℕ) : ℝ)≤
        (B : ℝ)*D.factorCount*Real.logb 2 (Nat.card X : ℝ) := by
  obtain ⟨B,hB,houter⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueFiniteSimpleBudgets.exists_uniform_degree_outer_log_budget hclass
  refine ⟨B+2,by omega,?_⟩
  intro R X _ _ _ _ D
  let L := Real.logb 2 (Nat.card X : ℝ)
  have hk0 : (0 : ℝ)≤D.factorCount := Nat.cast_nonneg _
  have hkl : (D.factorCount : ℝ)≤L := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2)
      (pow_pos (by norm_num : (0 : ℝ)<2) D.factorCount)
      (show (2 : ℝ)^D.factorCount≤Nat.card X by
        exact_mod_cast FiniteModelPrimitiveOrdinaryBudget.two_pow_factorCount_le_degree D)
    simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1 : ℝ)<2),mul_one] using! hh
  have hL : 0≤L := hk0.trans hkl
  have hcard := Nat.le_of_dvd
    (mul_pos (pow_pos (Nat.card_pos (α := Outer D.Simple)) D.factorCount)
      (Nat.factorial_pos D.factorCount))
    (PrimitiveSocleStrictOuterOrdinaryRecurrence.quotient_card_dvd_outer_wreath D)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2)
    (by exact_mod_cast Nat.card_pos (α := R ⧸ finiteGroupSocle R) :
      (0 : ℝ)<Nat.card (R ⧸ finiteGroupSocle R)) (by exact_mod_cast hcard :
      (Nat.card (R ⧸ finiteGroupSocle R) : ℝ)≤
        (Nat.card (Outer D.Simple) : ℝ)^D.factorCount * D.factorCount.factorial)
  have ho : (0 : ℝ)<Nat.card (Outer D.Simple) := by exact_mod_cast Nat.card_pos (α := Outer D.Simple)
  have hf : (0 : ℝ)<D.factorCount.factorial := by exact_mod_cast Nat.factorial_pos D.factorCount
  rw [Real.logb_mul (ne_of_gt (pow_pos ho _)) (ne_of_gt hf),Real.logb_pow] at hlog
  have hout := houter D
  have hfac := CFSGCoarsePrimitiveNumerics.factorial_logb_le_square D.factorCount
  have hmul := mul_le_mul_of_nonneg_left hout hk0
  have hfacprod : (D.factorCount : ℝ)^2≤(D.factorCount : ℝ)*L := by
    nlinarith [mul_le_mul_of_nonneg_left hkl hk0]
  have hk1 : (1 : ℝ)≤D.factorCount := by
    exact_mod_cast (show 1≤D.factorCount by have hh := D.factorCount_pos; omega)
  have hL1 : 1≤L := hk1.trans hkl
  have hprod1 : (1 : ℝ)≤(D.factorCount : ℝ)*L :=
    one_le_mul_of_one_le_of_one_le hk1 hL1
  have hnatlog := Real.natLog_le_logb (Nat.card (R ⧸ finiteGroupSocle R)) 2
  dsimp [L] at *
  push_cast
  nlinarith
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGPrimitiveSocleQuotientFactorLogBudget

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualPrimitiveSocleWreathFactorCount
open _root_.SymmetricSubgroupAsymptotics.CFSGActualPrimitiveSocleWreathFactorCount
open PrimitiveSocleRawStructure

theorem exists_uniform_envelope (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    ∃ B : ℕ, 1≤B ∧ ∃ C : ℝ, 1≤C ∧
      ∀ {R X : Type} [Group R] [Finite R] [Finite X] [MulAction R X]
        (D : NonaffineData R X) (t : ℕ) (ht : 2≤t)
        (Q : Subgroup (Equiv.Perm (Fin t))) (hQ : MulAction.IsPretransitive Q (Fin t)),
      let a := Nat.log 2 (Nat.card (R ⧸ finiteGroupSocle R))+1
      let q := MarkedC4.genRank Q
      (a : ℝ)≤(B : ℝ)*D.factorCount*Real.logb 2 (Nat.card X : ℝ) ∧
      (q : ℝ)≤C*((t : ℝ)/Real.sqrt (Real.logb 2 (t : ℝ))) ∧
      Nat.card (ActualFullWreathFamily.Family R Q (Fin t))≤
        (2^((t*a)*(t*a))*Nat.card (R ⧸ finiteGroupSocle R)^(t*q))*
        ((2^(t*D.factorCount)*
          (2*(1+(t*D.factorCount)*Nat.card (D.Simple ≃* D.Simple)))^(t*D.factorCount))*
          Nat.card D.Simple^((t*D.factorCount)*(t*a+q))) := by
  obtain ⟨B,hB,hlocal⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGPrimitiveSocleQuotientFactorLogBudget.exists_uniform_budget remaining hclass
  obtain ⟨C,hC,htop⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueWeakGeneratorBudget.exists_uniform_generator_budget remaining hclass
  refine ⟨B,hB,C,hC,?_⟩
  intro R X _ _ _ _ D t ht Q hQ
  dsimp only
  refine ⟨?_,htop t ht Q hQ,?_⟩
  · exact hlocal D
  · obtain ⟨f,hf⟩ := ActualFullWreathSemisimpleWholeCount.exists_tuple
      (MarkedC4.genRank Q) (le_refl _)
    have ha : Nat.card (R ⧸ finiteGroupSocle R)≤
        2^(Nat.log 2 (Nat.card (R ⧸ finiteGroupSocle R))+1) :=
      (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
    have hh := ActualPrimitiveSocleWreathWholeCount.card_family_le (Q := Q) (I := Fin t) D _ ha f hf
    simpa only [Nat.card_fin] using! hh
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualPrimitiveSocleWreathFactorCount

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualSimpleAutomorphismLogBudget
open _root_.SymmetricSubgroupAsymptotics.CFSGActualSimpleAutomorphismLogBudget
open PrimitiveSocleRawStructure

theorem exists_uniform_budget (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) :
    ∃ A : ℕ, 1≤A ∧ ∀ {R X : Type} [Group R] [Finite R] [Finite X] [MulAction R X]
      [FaithfulSMul R X] (D : NonaffineData R X) (hr : 2≤Nat.card X),
      Real.logb 2 (Nat.card (D.Simple ≃* D.Simple) : ℝ)≤
        (A : ℝ)*(Nat.card X : ℝ)*(Real.logb 2 (Nat.card X : ℝ))^3 := by
  obtain ⟨A,hA⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueFiniteSimpleBudgets.exists_uniform_automorphism_budget hclass
  refine ⟨9*A+1,by omega,?_⟩
  intro R X _ _ _ _ _ D hr
  obtain ⟨ell,hell⟩ := exists_leastProperIndex D.Simple
  let L := Real.logb 2 (Nat.card X : ℝ)
  have hk1 : (1 : ℝ)≤D.factorCount := by
    exact_mod_cast (show 1≤D.factorCount by have hh := D.factorCount_pos; omega)
  have hL1 : 1≤L := hk1.trans (ActualPrimitiveSocleLogSizeBounds.factorCount_le_log D)
  have hL0 : 0≤L := by linarith
  have hT0 : 0≤Real.logb 2 (Nat.card D.Simple : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (Nat.card_pos (α := D.Simple)))
  have hT : Real.logb 2 (Nat.card D.Simple : ℝ)≤(Nat.card X : ℝ)*L :=
    (le_mul_of_one_le_left hT0 hk1).trans (ActualPrimitiveSocleLogSizeBounds.socle_log_le D hr)
  have hellr := PrimitiveSocleLeastIndexDegreeComparison.least_index_le_degree D ell hell
  have hnatr : (Nat.log 2 ell : ℝ)≤L := by
    have hmono := Nat.log_mono_right (b := 2) hellr
    exact (by exact_mod_cast hmono : (Nat.log 2 ell : ℝ)≤Nat.log 2 (Nat.card X)).trans
      (Real.natLog_le_logb (Nat.card X) 2)
  have hsq : (((Nat.log 2 ell+2 : ℕ) : ℝ))^2≤9*L^2 := by
    push_cast
    have hnon : (0 : ℝ)≤Nat.log 2 ell := Nat.cast_nonneg _
    nlinarith
  have hcard := hA D ell hell
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2)
    (by exact_mod_cast Nat.card_pos (α := D.Simple ≃* D.Simple) :
      (0 : ℝ)<Nat.card (D.Simple ≃* D.Simple))
    (show (Nat.card (D.Simple ≃* D.Simple) : ℝ)≤
      (Nat.card D.Simple : ℝ)^(A*(Nat.log 2 ell+2)^2) by exact_mod_cast hcard)
  rw [Real.logb_pow] at hlog
  have hs := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg A)
  have hprod := mul_le_mul hs hT hT0 (by positivity : (0 : ℝ)≤(A : ℝ)*(9*L^2))
  push_cast at hprod hlog
  dsimp [L] at *
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (Nat.card X)) (pow_nonneg hL0 3)]
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualSimpleAutomorphismLogBudget

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualNonaffineWreathLargeLocal
open _root_.SymmetricSubgroupAsymptotics.CFSGActualNonaffineWreathLargeLocal
open PrimitiveSocleRawStructure

theorem uniform_large_local (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (ε : ℝ) (hε : 0<ε) :
    ∃ R0 : ℕ, ∀ {R X : Type} [Group R] [Finite R] [Finite X] [MulAction R X]
      [FaithfulSMul R X] (D : NonaffineData R X), R0≤Nat.card X → 2≤Nat.card X →
      ∀ t : ℕ, 2≤t → ∀ Q : Subgroup (Equiv.Perm (Fin t)),
        MulAction.IsPretransitive Q (Fin t) →
        (Nat.card (ActualFullWreathFamily.Family R Q (Fin t)) : ℝ)≤
          (2 : ℝ)^(ε*((Nat.card X*t : ℕ) : ℝ)^2) := by
  obtain ⟨B,hB,C,hC,hfamily⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualPrimitiveSocleWreathFactorCount.exists_uniform_envelope remaining hclass
  obtain ⟨A,hA,hauto⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualSimpleAutomorphismLogBudget.exists_uniform_budget remaining hclass
  obtain ⟨R0,hscalar⟩ := LMMPrimitiveSocleWreathEnvelopeNumerics.wholeCount_large_local
    (A : ℝ) (B : ℝ) C (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) ε hε
  refine ⟨R0,?_⟩
  intro R X _ _ _ _ _ D hlarge hr t ht Q hQ
  obtain ⟨ha,hq,hcount⟩ := hfamily D t ht Q hQ
  have hT0 : 0≤Real.logb 2 (Nat.card D.Simple : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (Nat.card_pos (α := D.Simple)))
  have hk1 : (1 : ℝ)≤D.factorCount := by
    exact_mod_cast (show 1≤D.factorCount by have hh := D.factorCount_pos; omega)
  have hblog : Real.logb 2 (Nat.card D.Simple : ℝ)≤
      (Nat.card X : ℝ)*Real.logb 2 (Nat.card X : ℝ) :=
    (le_mul_of_one_le_left hT0 hk1).trans (ActualPrimitiveSocleLogSizeBounds.socle_log_le D hr)
  have hslog := CFSGNonaffinePrimitivePolylogRank.logb_le_natLog_add_one
    (Nat.card (R ⧸ finiteGroupSocle R)) (Nat.card_pos)
  have hh := hscalar (Nat.card X) t D.factorCount
    (Nat.log 2 (Nat.card (R ⧸ finiteGroupSocle R))+1) (MarkedC4.genRank Q)
    (Nat.card (R ⧸ finiteGroupSocle R)) (Nat.card D.Simple)
    (Nat.card (D.Simple ≃* D.Simple)) hlarge hr ht
    (Nat.card_pos) (Nat.card_pos) (Nat.card_pos)
    (ActualPrimitiveSocleLogSizeBounds.factorCount_le_log D) ha
    (by simpa only [Nat.cast_add,Nat.cast_one] using! hslog) hblog (hauto D hr)
    (by simpa only [mul_div_assoc] using! hq)
  have hc : Nat.card (ActualFullWreathFamily.Family R Q (Fin t))≤
      LMMPrimitiveSocleWreathEnvelopeNumerics.wholeCount t D.factorCount
        (Nat.log 2 (Nat.card (R ⧸ finiteGroupSocle R))+1) (MarkedC4.genRank Q)
        (Nat.card (R ⧸ finiteGroupSocle R)) (Nat.card D.Simple)
        (Nat.card (D.Simple ≃* D.Simple)) := by
    simpa only [LMMPrimitiveSocleWreathEnvelopeNumerics.wholeCount,
      LMMHomogeneousSupportNumerics.supportCount,pow_two] using! hcount
  have hcR : (Nat.card (ActualFullWreathFamily.Family R Q (Fin t)) : ℝ)≤
      (LMMPrimitiveSocleWreathEnvelopeNumerics.wholeCount t D.factorCount
        (Nat.log 2 (Nat.card (R ⧸ finiteGroupSocle R))+1) (MarkedC4.genRank Q)
        (Nat.card (R ⧸ finiteGroupSocle R)) (Nat.card D.Simple)
        (Nat.card (D.Simple ≃* D.Simple)) : ℝ) := by exact_mod_cast hc
  exact hcR.trans hh
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualNonaffineWreathLargeLocal

namespace SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualPrimitiveWreathLargeLocal
open _root_.SymmetricSubgroupAsymptotics.CFSGActualPrimitiveWreathLargeLocal
open PrimitiveSocleRawStructure

theorem uniform_large_local (remaining : NativeExtendedCatalogueLMMNumericalCallback) (hclass : CFSGCatalogueWithNativeGTwoFFour.Classification) (ε : ℝ) (hε : 0<ε) :
    ∃ R0 : ℕ, ∀ {R X : Type} [Group R] [Finite R] [Finite X] [MulAction R X]
      [FaithfulSMul R X] [Nontrivial X] [MulAction.IsPreprimitive R X],
      R0≤Nat.card X → 2≤Nat.card X →
      ∀ t : ℕ, 2≤t → ∀ Q : Subgroup (Equiv.Perm (Fin t)),
        MulAction.IsPretransitive Q (Fin t) →
        (Nat.card (ActualFullWreathFamily.Family R Q (Fin t)) : ℝ)≤
          (2 : ℝ)^(ε*((Nat.card X*t : ℕ) : ℝ)^2) := by
  obtain ⟨RA,hA⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualAffineWreathLargeLocal.uniform_large_local remaining hclass ε hε
  obtain ⟨RN,hN⟩ := _root_.SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualNonaffineWreathLargeLocal.uniform_large_local remaining hclass ε hε
  refine ⟨max RA RN,?_⟩
  intro R X _ _ _ _ _ _ _ hlarge hr t ht Q hQ
  obtain ⟨D | P⟩ := publishedONanScottStructure R X
  · exact hN D ((le_max_right _ _).trans hlarge) hr t ht Q hQ
  · exact hA P (Classical.choice inferInstance) ((le_max_left _ _).trans hlarge) hr t ht Q hQ
end SymmetricSubgroupAsymptotics.NativeExtendedCatalogueLMM.CFSGActualPrimitiveWreathLargeLocal
