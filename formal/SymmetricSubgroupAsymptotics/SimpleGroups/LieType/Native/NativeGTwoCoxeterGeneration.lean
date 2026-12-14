module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeGTwoCoxeterRootRecovery
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCrossTorusRootExtraction
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGTwoGenerationBasic

@[expose] public section

/-! Short-first native G2 generating pair, uniformly for every finite q>=3. -/
set_option autoImplicit false
noncomputable section
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.G2.rank := ⟨by decide +kernel⟩
open scoped Classical commutatorElement
namespace SymmetricSubgroupAsymptotics.NativeGTwoCoxeterGeneration
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open NativeCoxeterTorusRootScaling NativeFFourCoxeterBootstrapGeometry
open NativeGTwoCoxeterGeometry NativeGTwoCoxeterConjugation NativeGTwoCoxeterRootRecovery
variable (K : Type) [Field K] [Finite K]

 theorem all_short_root_mem (hq : 3≤Nat.card K) (t : Kˣ)
    (ht : ∀ u : Kˣ,u∈Subgroup.zpowers t) : ∀ a : K, R K shortRoot a∈candidate K t := by
  let H := candidate K t
  let Tp := W K*T K t*(W K)⁻¹
  let S := (W K)⁻¹*T K t*W K
  let Y := R K shortRoot 1*W K
  have hT : T K t∈H := Subgroup.subset_closure (by simp [H])
  have hY : Y∈H := cleaned_mem K hq t ht
  have hS : S∈H := inverse_torus_mem K hq t ht
  have hscaleP (a : K) : Tp*R K shortRoot a*Tp⁻¹=R K shortRoot (((t⁻¹ : Kˣ):K)*a) := by
    have hv : (backwardRoot .G2 word shortRoot).val 0 = -1 := by rw [backward_short]; rfl
    simpa only [Tp,hv,zpow_neg_one] using forward_T_scaling K t shortRoot a
  have hscaleS (a : K) : S*R K shortRoot a*S⁻¹=R K shortRoot ((t:K)*a) := by
    have hv : (rootWord .G2 word • shortRoot).val 0=1 := by rw [forward_short]; rfl
    simpa only [S,hv,zpow_one] using backward_T_scaling K t shortRoot a
  have hU : Y*T K t*Y⁻¹=R K shortRoot 1*Tp*(R K shortRoot 1)⁻¹ := by
    dsimp only [Y,Tp]
    group
  have hx := CFSGCrossTorusRootExtraction.cross_commutator
    (R K shortRoot) ((rootOperatorFamily .G2).eltElement_add shortRoot)
    ((rootOperatorFamily .G2).eltElement_zero shortRoot) Tp S
    (((t⁻¹ : Kˣ):K)) (t:K) hscaleP hscaleS (conjugate_tori_commute K t)
  have hm : R K shortRoot ((1-((t⁻¹ : Kˣ):K))*(1-(t:K)))∈H := by
    have hu := H.mul_mem (H.mul_mem hY hT) (H.inv_mem hY)
    have hc : ⁅Y*T K t*Y⁻¹,S⁆∈H := by
      rw [commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem hu hS) (H.inv_mem hu)) (H.inv_mem hS)
    rw [hU,hx] at hc
    exact hc
  have ht1 : (t:K)≠1 := CFSGOrthogonalDGenerationScalarFilter.primitive_ne_one hq t ht
  have hi1 : ((t⁻¹ : Kˣ):K)≠1 := by
    intro h
    exact ht1 (congrArg Units.val (inv_eq_one.mp (Units.ext h : t⁻¹=1)))
  exact CFSGOrthogonalDGenerationPrimitiveRootSaturation.all_parameters_of_primitive_scaling
    (R K shortRoot) ((rootOperatorFamily .G2).eltElement_zero shortRoot)
    ((rootOperatorFamily .G2).eltElement_add shortRoot) H S hS t ht hscaleS _
    (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hi1)) (sub_ne_zero.mpr (Ne.symm ht1))) hm

 theorem weyl_mem (hq : 3≤Nat.card K) (t : Kˣ)
    (ht : ∀ u : Kˣ,u∈Subgroup.zpowers t) : W K∈candidate K t := by
  have hh := (candidate K t).mul_mem ((candidate K t).inv_mem (all_short_root_mem K hq t ht 1))
    (cleaned_mem K hq t ht)
  simpa only [mul_assoc,inv_mul_cancel_left] using hh

 theorem candidate_eq_top (hq : 3≤Nat.card K) (t : Kˣ)
    (ht : ∀ u : Kˣ,u∈Subgroup.zpowers t) : candidate K t=⊤ := by
  let H := candidate K t
  have hw : weylWord .G2 K word∈H := weyl_mem K hq t ht
  have hs := all_short_root_mem K hq t ht
  have hl := all_long_root_mem K hq t ht
  have hroot : rootWord .G2 word • (-simpleRoot .G2 0)=longRoot := by
    calc
      _ = rootWord .G2 word • backwardRoot .G2 word longRoot :=
        congrArg (fun α : Root .G2 => rootWord .G2 word • α) backward_long.symm
      _ = longRoot := smul_inv_smul _ _
  have hn0 : ∀ a : K, (rootOperatorFamily .G2).eltElement (-simpleRoot .G2 0) a∈H := by
    apply root_parameters_backward K .G2 word H hw (-simpleRoot .G2 0)
    simpa only [hroot,R] using hl
  have hp0 := root_parameters_power K .G2 word H hw (-simpleRoot .G2 0) hn0 3
  simp only [third_neg,neg_neg] at hp0
  have hp1 : ∀ a : K, (rootOperatorFamily .G2).eltElement (simpleRoot .G2 1) a∈H := hs
  have hn1 := root_parameters_power K .G2 word H hw (simpleRoot .G2 1) hp1 3
  simp only [third_neg] at hn1
  have hp (i : Fin Tag.G2.rank) :
      ∀ a : K, (rootOperatorFamily .G2).eltElement (simpleRoot .G2 i) a∈H := by
    change Fin 2 at i
    fin_cases i
    · change ∀ a : K, (rootOperatorFamily .G2).eltElement (simpleRoot .G2 (0 : Fin Tag.G2.rank)) a∈H
      exact hp0
    · change ∀ a : K, (rootOperatorFamily .G2).eltElement (simpleRoot .G2 (1 : Fin Tag.G2.rank)) a∈H
      exact hp1
  have hn (i : Fin Tag.G2.rank) :
      ∀ a : K, (rootOperatorFamily .G2).eltElement (-simpleRoot .G2 i) a∈H := by
    change Fin 2 at i
    fin_cases i
    · change ∀ a : K, (rootOperatorFamily .G2).eltElement (-simpleRoot .G2 (0 : Fin Tag.G2.rank)) a∈H
      exact hn0
    · change ∀ a : K, (rootOperatorFamily .G2).eltElement (-simpleRoot .G2 (1 : Fin Tag.G2.rank)) a∈H
      exact hn1
  have hm : H.map (adjointGroup .G2 K).subtype=adjointGroup .G2 K := by
    apply le_antisymm
    · rintro x ⟨y,hy,rfl⟩
      exact y.property
    · apply (Subgroup.closure_le _).mpr
      rintro g ⟨i,c,hg | hg⟩
      · have he : g=xUnit .G2 K i c := Units.ext hg
        subst g
        exact ⟨(rootOperatorFamily .G2).eltElement (simpleRoot .G2 i) c,hp i c,
          (rootOperatorFamily .G2).eltUnit_simple i c⟩
      · have he : g=yUnit .G2 K i c := Units.ext hg
        subst g
        exact ⟨(rootOperatorFamily .G2).eltElement (-simpleRoot .G2 i) c,hn i c,
          (rootOperatorFamily .G2).eltUnit_neg_simple i c⟩
  apply top_unique
  intro x _
  have hx : x.val ∈ H.map (adjointGroup .G2 K).subtype := by
    rw [hm]
    exact x.property
  obtain ⟨y,hy,he⟩ := hx
  exact (Subtype.ext he : y=x) ▸ hy

 theorem twoGenerated (hq : 3≤Nat.card K) : CFSGGeneration.TwoGenerated (adjointGroup .G2 K) := by
  obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨{T K t,seed K},?_,Finset.card_le_two⟩
  simpa only [candidate,Finset.coe_insert,Finset.coe_singleton] using candidate_eq_top K hq t ht

end SymmetricSubgroupAsymptotics.NativeGTwoCoxeterGeneration
