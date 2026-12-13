module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFFourCoxeterRootRecovery
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFFourCoxeterBootstrapGeometry
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCrossTorusRootExtraction
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGTwoGenerationBasic

@[expose] public section

/-! Explicit native F4 generating pair for |K|>=4, including bad characteristic.
The two smaller fields are deliberately not asserted by this theorem. -/
set_option autoImplicit false
noncomputable section
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.F4.rank := ⟨by decide +kernel⟩
open scoped Classical commutatorElement
namespace SymmetricSubgroupAsymptotics.NativeFFourCoxeterGeneration
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open NativeCoxeterTorusRootScaling NativeFFourCoxeterRootRecovery
open NativeFFourCoxeterBootstrapGeometry
variable (K : Type) [Field K] [Finite K]

 theorem all_first_root_mem_candidate (hq : 4 ≤ Nat.card K) (t : Kˣ)
    (ht : ∀ u : Kˣ, u ∈ Subgroup.zpowers t) :
    ∀ a : K, xElement (τ := .F4) 0 a ∈ candidate K t := by
  let H := candidate K t
  let A : adjointGroup .F4 K := xElement 0 1
  let W := weylWord .F4 K f4CoxeterWord
  let Y := A*W
  let T := torusSeed K t
  let Tp := W*T*W⁻¹
  let S := W⁻¹*T*W
  let T2 := weylWord .F4 K (f4CoxeterWord++f4CoxeterWord)*T*
    (weylWord .F4 K (f4CoxeterWord++f4CoxeterWord))⁻¹
  let μ : K := (((t⁻¹ : Kˣ):K)^2)
  have hT : T∈H := Subgroup.subset_closure (by simp [T,H])
  have hY : Y∈H := cleaned_coxeter_mem_candidate K hq t ht
  have hS : S∈H := inverse_conjugate_torus_mem_candidate K hq t ht
  have hfix : Tp*A*Tp⁻¹=A := f4_conjugate_fixes_zero K t 1
  have hcomm : Tp*A=A*Tp := by
    calc
      _ = (Tp*A*Tp⁻¹)*Tp := by group
      _ = A*Tp := by rw [hfix]
  have hp : Y*T*Y⁻¹=Tp := by
    calc
      _ = A*Tp*A⁻¹ := by dsimp only [Y,Tp]; group
      _ = Tp := by rw [← hcomm]; group
  have hTp : Tp∈H := hp ▸ H.mul_mem (H.mul_mem hY hT) (H.inv_mem hY)
  have hW2 : weylWord .F4 K (f4CoxeterWord++f4CoxeterWord)=W*W := by
    simp only [W,weylWord,List.map_append,List.prod_append]
  have hU : Y*Tp*Y⁻¹=A*T2*A⁻¹ := by
    dsimp only [T2]
    rw [hW2]
    dsimp only [Y,Tp]
    group
  have hscaleS (a : K) : S*xElement 0 a*S⁻¹=xElement 0 (μ*a) :=
    inverse_torus_scale_zero K t a
  have hscale2 (a : K) : T2*xElement 0 a*T2⁻¹=xElement 0 (μ*a) :=
    double_torus_scale_zero K t a
  have hc : Commute T2 S := inverse_and_double_tori_commute K t
  have hμ : μ ≠ 1 := by
    intro he
    have hh : (t⁻¹)^2=(1 : Kˣ) := Units.ext (by
      simpa only [Units.val_pow_eq_pow_val,Units.val_one] using he)
    have hd := orderOf_dvd_of_pow_eq_one hh
    have hti : ∀ u : Kˣ, u∈Subgroup.zpowers (t⁻¹) := by
      intro u
      simpa only [Subgroup.zpowers_inv] using ht u
    rw [orderOf_eq_card_of_forall_mem_zpowers hti,Nat.card_units] at hd
    have hh' := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have hextract := CFSGCrossTorusRootExtraction.cross_commutator
    (fun a => xElement (τ := .F4) 0 a) (xElement_add 0) (xElement_zero 0)
    T2 S μ μ hscale2 hscaleS hc
  have hroot : xElement (τ := .F4) 0 ((1-μ)^2)∈H := by
    have hu := H.mul_mem (H.mul_mem hY hTp) (H.inv_mem hY)
    have hh : ⁅Y*Tp*Y⁻¹,S⁆∈H := by
      rw [commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem hu hS) (H.inv_mem hu)) (H.inv_mem hS)
    rw [hU,hextract] at hh
    simpa only [pow_two] using hh
  have hti : ∀ u : Kˣ, u∈Subgroup.zpowers (t⁻¹) := by
    intro u
    simpa only [Subgroup.zpowers_inv] using ht u
  exact CFSGCrossTorusRootExtraction.all_parameters_of_primitive_square_scaling
    (fun a => xElement (τ := .F4) 0 a) (xElement_zero 0) (xElement_add 0)
    H S hS t⁻¹ hti hscaleS _
    (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hμ))) hroot

 theorem weyl_mem_candidate (hq : 4 ≤ Nat.card K) (t : Kˣ)
    (ht : ∀ u : Kˣ, u∈Subgroup.zpowers t) :
    weylWord .F4 K f4CoxeterWord∈candidate K t := by
  have hh := (candidate K t).mul_mem
    ((candidate K t).inv_mem (all_first_root_mem_candidate K hq t ht 1))
    (cleaned_coxeter_mem_candidate K hq t ht)
  simpa only [mul_assoc,inv_mul_cancel_left] using hh

 theorem candidate_eq_top (hq : 4 ≤ Nat.card K) (t : Kˣ)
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

 theorem twoGenerated (hq : 4 ≤ Nat.card K) : CFSGGeneration.TwoGenerated (adjointGroup .F4 K) := by
  obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨{torusSeed K t,coxeterSeed K},?_,Finset.card_le_two⟩
  simpa only [candidate,Finset.coe_insert,Finset.coe_singleton] using candidate_eq_top K hq t ht

end SymmetricSubgroupAsymptotics.NativeFFourCoxeterGeneration
