module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFFourFieldThreeTorus
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGUnequalTwoRootExtraction
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCrossTorusRootExtraction
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDGenerationScalarFilter
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGTwoGenerationBasic
public import CFSG.LieType.Chevalley.LangStronglyOrthogonalCommute

@[expose] public section

/-! A different literal torus proves native F4(3) two-generation. -/
set_option autoImplicit false
noncomputable section
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.F4.rank := ⟨by decide +kernel⟩
open scoped Classical commutatorElement
namespace SymmetricSubgroupAsymptotics.NativeFFourFieldThreeGeneration
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open NativeCoxeterTorusRootScaling NativeFFourCoxeterBootstrapGeometry
open NativeTorusWordConjugation NativeFFourFieldThreeTorus
variable (K : Type) [Field K] [Finite K]

 def seed : adjointGroup .F4 K := xElement 0 1*xElement 3 1*W K
 def candidate (t : Kˣ) : Subgroup (adjointGroup .F4 K) :=
    Subgroup.closure ({T K t,seed K} : Set (adjointGroup .F4 K))
 theorem unit_square (hq : Nat.card K=3) (t : Kˣ) : t^2=1 := by
  have h : t^Nat.card (Kˣ)=1 := pow_card_eq_one'
  simpa only [Nat.card_units,hq,show (3:ℕ)-1=2 by decide] using h

private theorem root_commute (a b : K) : Commute (xElement (τ := .F4) 0 a) (xElement 3 b) := by
  change xElement (τ := .F4) 0 a*xElement 3 b=xElement 3 b*xElement 0 a
  apply Subtype.ext
  change xUnit .F4 K 0 a*xUnit .F4 K 3 b = xUnit .F4 K 3 b*xUnit .F4 K 0 a
  simpa only [pinnedX_single] using
    pinnedX_commute_of_iform_eq_zero K (isRoot_single .F4 0) (isRoot_single .F4 3)
      (by decide +kernel) (by rw [← mem_rootFinset]; decide +kernel) a b

 theorem all_last_root_mem_candidate (hq : Nat.card K=3) (t : Kˣ)
    (ht : ∀ u : Kˣ,u∈Subgroup.zpowers t) : ∀ a : K,xElement (τ := .F4) 3 a∈candidate K t := by
  have ht1 : (t:K)≠1 := CFSGOrthogonalDGenerationScalarFilter.primitive_ne_one (by omega) t ht
  exact CFSGUnequalTwoRootExtraction.all_second_parameters
    (fun a => xElement (τ := .F4) 0 a) (fun a => xElement (τ := .F4) 3 a)
    (xElement_add 0) (xElement_zero 0) (xElement_add 3) (xElement_zero 3)
    (root_commute K) (T K t) (W K) t (t:K) (t:K) ht ht1 ht1
    (fixes_first K t (unit_square K hq t)) (scales_last K t)
    (forward_first K t (unit_square K hq t)) (forward_last K t)
    (forward_commute_base .F4 K (parameters K t) f4CoxeterWord) (candidate K t)
    (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp [seed]))

 theorem cleaned_mem (hq : Nat.card K=3) (t : Kˣ)
    (ht : ∀ u : Kˣ,u∈Subgroup.zpowers t) : xElement (τ := .F4) 0 1*W K∈candidate K t :=
  CFSGOrthogonalDGenerationScalarFilter.cleaned_word_mem
    (fun a => xElement (τ := .F4) 0 a) (fun a => xElement (τ := .F4) 3 a)
    (root_commute K 1 1) (W K) (candidate K t) (all_last_root_mem_candidate K hq t ht 1)
    (Subgroup.subset_closure (by simp [seed]))

 theorem inverse_torus_mem (hq : Nat.card K=3) (t : Kˣ)
    (ht : ∀ u : Kˣ,u∈Subgroup.zpowers t) : (W K)⁻¹*T K t*W K∈candidate K t := by
  have hf := fixes_first K t (unit_square K hq t) 1
  have hc : T K t*xElement 0 1=xElement 0 1*T K t := by
    calc
      _ = (T K t*xElement 0 1*(T K t)⁻¹)*T K t := by group
      _ = _ := by rw [hf]
  have he : (xElement (τ := .F4) 0 1*W K)⁻¹*T K t*(xElement 0 1*W K)=
      (W K)⁻¹*T K t*W K := by
    have hh : (xElement (τ := .F4) 0 1)⁻¹*T K t*xElement 0 1=T K t := by
      calc
        _ = (xElement (τ := .F4) 0 1)⁻¹*(T K t*xElement 0 1) := by group
        _ = _ := by rw [hc]; group
    calc
      _ = (W K)⁻¹*((xElement (τ := .F4) 0 1)⁻¹*T K t*xElement 0 1)*W K := by group
      _ = _ := by rw [hh]
  have hy := cleaned_mem K hq t ht
  have hT : T K t ∈ candidate K t := Subgroup.subset_closure (by simp)
  have hh : (xElement (τ := .F4) 0 1*W K)⁻¹*T K t*(xElement 0 1*W K) ∈ candidate K t :=
    (candidate K t).mul_mem ((candidate K t).mul_mem ((candidate K t).inv_mem hy) hT) hy
  rw [he] at hh
  exact hh

 theorem all_first_root_mem_candidate (hq : Nat.card K=3) (t : Kˣ)
    (ht : ∀ u : Kˣ,u∈Subgroup.zpowers t) : ∀ a : K,xElement (τ := .F4) 0 a∈candidate K t := by
  let H := candidate K t
  let Tp := W K*T K t*(W K)⁻¹
  let S := (W K)⁻¹*T K t*W K
  let Y := xElement (τ := .F4) 0 1*W K
  have ht2 := unit_square K hq t
  have hT : T K t∈H := Subgroup.subset_closure (by simp [H])
  have hY : Y∈H := cleaned_mem K hq t ht
  have hS : S∈H := inverse_torus_mem K hq t ht
  have hU : Y*T K t*Y⁻¹=xElement (τ := .F4) 0 1*Tp*(xElement 0 1)⁻¹ := by
    dsimp only [Y,Tp]
    group
  have hx := CFSGCrossTorusRootExtraction.cross_commutator
    (fun a => xElement (τ := .F4) 0 a) (xElement_add 0) (xElement_zero 0)
    Tp S (t:K) (t:K) (forward_first K t ht2) (backward_first K t ht2)
    (forward_commute_backward .F4 K (parameters K t) f4CoxeterWord)
  have hm : xElement (τ := .F4) 0 ((1-(t:K))^2)∈H := by
    have hu := H.mul_mem (H.mul_mem hY hT) (H.inv_mem hY)
    have hc : ⁅Y*T K t*Y⁻¹,S⁆∈H := by
      rw [commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem hu hS) (H.inv_mem hu)) (H.inv_mem hS)
    rw [hU,hx] at hc
    simpa only [pow_two] using hc
  have ht1 : (t:K)≠1 := CFSGOrthogonalDGenerationScalarFilter.primitive_ne_one (by omega) t ht
  exact CFSGOrthogonalDGenerationPrimitiveRootSaturation.all_parameters_of_primitive_scaling
    (fun a => xElement (τ := .F4) 0 a) (xElement_zero 0) (xElement_add 0) H S hS t ht
    (backward_first K t ht2) _ (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm ht1))) hm

 theorem weyl_mem_candidate (hq : Nat.card K=3) (t : Kˣ)
    (ht : ∀ u : Kˣ,u∈Subgroup.zpowers t) : W K∈candidate K t := by
  have hh := (candidate K t).mul_mem
    ((candidate K t).inv_mem (all_first_root_mem_candidate K hq t ht 1)) (cleaned_mem K hq t ht)
  simpa only [mul_assoc,inv_mul_cancel_left] using hh
 theorem candidate_eq_top (hq : Nat.card K=3) (t : Kˣ)
    (ht : ∀ u : Kˣ, u∈Subgroup.zpowers t) : candidate K t=⊤ := by
  let H := candidate K t
  have hw := weyl_mem_candidate K hq t ht
  have h0 := all_first_root_mem_candidate K hq t ht
  have h3 := all_last_root_mem_candidate K hq t ht
  have h0' : ∀ a : K, (rootOperatorFamily .F4).eltElement (simpleRoot .F4 0) a∈H := by
    simpa only [eltElement_simpleRoot] using h0
  have h3' : ∀ a : K, (rootOperatorFamily .F4).eltElement (simpleRoot .F4 3) a∈H := by
    simpa only [eltElement_simpleRoot] using h3
  have h1 := root_parameters_forward K .F4 f4CoxeterWord H hw (simpleRoot .F4 0) h0'
  rw [forward_zero] at h1
  have h2 : ∀ a : K, (rootOperatorFamily .F4).eltElement (simpleRoot .F4 2) a∈H := by
    apply root_parameters_backward K .F4 f4CoxeterWord H hw (simpleRoot .F4 2)
    simpa only [forward_two] using h3'
  have hpos (i : Fin Tag.F4.rank) :
      ∀ a : K, (rootOperatorFamily .F4).eltElement (simpleRoot .F4 i) a∈H := by
    change Fin 4 at i
    fin_cases i
    · change ∀ a : K, (rootOperatorFamily .F4).eltElement (simpleRoot .F4 (0 : Fin Tag.F4.rank)) a∈H
      exact h0'
    · change ∀ a : K, (rootOperatorFamily .F4).eltElement (simpleRoot .F4 (1 : Fin Tag.F4.rank)) a∈H
      exact h1
    · change ∀ a : K, (rootOperatorFamily .F4).eltElement (simpleRoot .F4 (2 : Fin Tag.F4.rank)) a∈H
      exact h2
    · change ∀ a : K, (rootOperatorFamily .F4).eltElement (simpleRoot .F4 (3 : Fin Tag.F4.rank)) a∈H
      exact h3'
  have hneg (i : Fin Tag.F4.rank) :
      ∀ a : K, (rootOperatorFamily .F4).eltElement (-simpleRoot .F4 i) a∈H := by
    have hh := root_parameters_power K .F4 f4CoxeterWord H hw (simpleRoot .F4 i) (hpos i) 6
    simpa only [sixth_neg] using hh
  have hm : H.map (adjointGroup .F4 K).subtype=adjointGroup .F4 K := by
    apply le_antisymm
    · rintro x ⟨y,hy,rfl⟩
      exact y.property
    · apply (Subgroup.closure_le _).mpr
      rintro g ⟨i,c,hg | hg⟩
      · have he : g=xUnit .F4 K i c := Units.ext hg
        subst g
        exact ⟨(rootOperatorFamily .F4).eltElement (simpleRoot .F4 i) c,hpos i c,
          (rootOperatorFamily .F4).eltUnit_simple i c⟩
      · have he : g=yUnit .F4 K i c := Units.ext hg
        subst g
        exact ⟨(rootOperatorFamily .F4).eltElement (-simpleRoot .F4 i) c,hneg i c,
          (rootOperatorFamily .F4).eltUnit_neg_simple i c⟩
  apply top_unique
  intro x _
  have hx : x.val ∈ H.map (adjointGroup .F4 K).subtype := by
    rw [hm]
    exact x.property
  obtain ⟨y,hy,he⟩ := hx
  exact (Subtype.ext he : y=x) ▸ hy

 theorem twoGenerated (hq : Nat.card K=3) : CFSGGeneration.TwoGenerated (adjointGroup .F4 K) := by
  obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨{T K t,seed K},?_,Finset.card_le_two⟩
  simpa only [candidate,Finset.coe_insert,Finset.coe_singleton] using candidate_eq_top K hq t ht

end SymmetricSubgroupAsymptotics.NativeFFourFieldThreeGeneration
