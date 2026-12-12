module

public import CFSG.LieType.Chevalley.RootConj
public import CFSG.LieType.Chevalley.BorelStructure

@[expose] public section

/-! Genuine Weyl-word transport computes conjugated-torus root weights.
All root-word signs cancel twice; no choice of positive sign is assumed. -/
set_option autoImplicit false
noncomputable section
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.F4.rank := ⟨by decide +kernel⟩
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.G2.rank := ⟨by decide +kernel⟩
namespace SymmetricSubgroupAsymptotics.NativeCoxeterTorusRootScaling
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

 def weylWord (τ : Tag) (K : Type) [Field K] (ω : List (Fin τ.rank)) :
    adjointGroup τ K := (ω.map (weylElement τ K)).prod
 def rootWord (τ : Tag) (ω : List (Fin τ.rank)) : WeylGroup τ :=
    (ω.map (simple τ)).prod
 def backwardRoot (τ : Tag) (ω : List (Fin τ.rank)) (α : Root τ) : Root τ :=
    (rootWord τ ω)⁻¹ • α
 def backwardWeight (τ : Tag) (ω : List (Fin τ.rank))
    (i : Fin τ.rank) (α : Root τ) : ℤ :=
    ∑ j, τ.cartan i j * (backwardRoot τ ω α).val j

 theorem vector_word_action (τ : Tag) (ω : List (Fin τ.rank)) (v : Fin τ.rank → ℤ) :
    rootWord τ ω • v = ω.foldr (reflect τ) v := by
  induction ω with
  | nil => simp only [rootWord,List.map_nil,List.prod_nil,one_smul,List.foldr_nil]
  | cons i ω ih =>
    simpa only [rootWord,List.map_cons,List.prod_cons,mul_smul,simple_smul,List.foldr_cons] using
      congrArg (reflect τ i) ih

 theorem backward_root_value (τ : Tag) (ω : List (Fin τ.rank)) (α : Root τ) :
    (backwardRoot τ ω α).val = ω.reverse.foldr (reflect τ) α.val := by
  change ((((coxeterSystem τ).wordProd ω)⁻¹ • α) : Root τ).val = _
  rw [coe_smul_root,←CoxeterSystem.wordProd_reverse]
  exact vector_word_action τ ω.reverse α.val

 theorem conjugated_torus_scaling (τ : Tag) (K : Type) [Field K]
    (ω : List (Fin τ.rank)) (i : Fin τ.rank) (t : Kˣ) (α : Root τ) (a : K) :
    (weylWord τ K ω * torusElement τ K i t * (weylWord τ K ω)⁻¹) *
      (rootOperatorFamily τ).eltElement α a *
      (weylWord τ K ω * torusElement τ K i t * (weylWord τ K ω)⁻¹)⁻¹ =
    (rootOperatorFamily τ).eltElement α
      (((t ^ backwardWeight τ ω i α : Kˣ) : K) * a) := by
  let β := backwardRoot τ ω α
  let W := weylWord τ K ω
  let T := torusElement τ K i t
  let k : K := ((t ^ backwardWeight τ ω i α : Kˣ) : K)
  obtain ⟨ε,hε,hεmap⟩ := exists_conj_prod_weylElement (K := K) ω β
  have hp (c : K) : W * (rootOperatorFamily τ).eltElement β c * W⁻¹ =
      (rootOperatorFamily τ).eltElement α (ε*c) := by
    have hh := hεmap c
    change W * (rootOperatorFamily τ).eltElement β c * W⁻¹ =
      (rootOperatorFamily τ).eltElement (rootWord τ ω • ((rootWord τ ω)⁻¹ • α)) (ε*c) at hh
    simpa only [smul_inv_smul] using hh
  have he : W * (rootOperatorFamily τ).eltElement β (ε*a) * W⁻¹ =
      (rootOperatorFamily τ).eltElement α a := by
    rw [hp]
    congr 1
    rcases hε with rfl | rfl <;> ring
  change (W*T*W⁻¹) * (rootOperatorFamily τ).eltElement α a * (W*T*W⁻¹)⁻¹ =
    (rootOperatorFamily τ).eltElement α (k*a)
  calc
    _ = W*(T*(rootOperatorFamily τ).eltElement β (ε*a)*T⁻¹)*W⁻¹ := by
      rw [← he]
      group
    _ = W*(rootOperatorFamily τ).eltElement β (k*(ε*a))*W⁻¹ := by
      rw [RootOperatorFamily.torusElement_mul_eltElement_mul_inv]
      rfl
    _ = (rootOperatorFamily τ).eltElement α (ε*(k*(ε*a))) := hp _
    _ = (rootOperatorFamily τ).eltElement α (k*a) := by
      congr 1
      rcases hε with rfl | rfl <;> ring

 theorem weylWord_mem_normalizer_torus (τ : Tag) (K : Type) [Field K]
    (ω : List (Fin τ.rank)) :
    ((weylWord τ K ω : adjointGroup τ K) : ModGL τ K) ∈
      Subgroup.normalizer ((torusGroup τ K : Subgroup (ModGL τ K)) : Set (ModGL τ K)) := by
  have hcoe : ((weylWord τ K ω : adjointGroup τ K) : ModGL τ K) =
      (ω.map (fun j => weylElt τ K j 1)).prod := by
    rw [weylWord, Subgroup.val_list_prod, List.map_map]
    congr 1

  rw [hcoe]
  apply list_prod_mem
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact weylElt_mem_normalizer_torus τ K j 1

 theorem conjugated_torus_commute (τ : Tag) (K : Type) [Field K]
    (ω : List (Fin τ.rank)) (i : Fin τ.rank) (t : Kˣ) :
    Commute (weylWord τ K ω * torusElement τ K i t * (weylWord τ K ω)⁻¹)
      (torusElement τ K i t) := by
  have hw : ((weylWord τ K ω : adjointGroup τ K) : ModGL τ K) ∈
      Subgroup.normalizer ((torusGroup τ K : Subgroup (ModGL τ K)) : Set (ModGL τ K)) := by
    exact weylWord_mem_normalizer_torus τ K ω
  have ht := torusElt_mem_torusGroup (τ := τ) (R := K) i t
  have hc := (Subgroup.mem_normalizer_iff.mp hw (torusElt τ K i t)).mp ht
  change (weylWord τ K ω * torusElement τ K i t * (weylWord τ K ω)⁻¹) *
      torusElement τ K i t = torusElement τ K i t *
        (weylWord τ K ω * torusElement τ K i t * (weylWord τ K ω)⁻¹)
  apply Subtype.ext
  exact mul_comm_of_mem_diagonalGroup (torusGroup_le_diagonalGroup hc)
    (torusGroup_le_diagonalGroup ht)

 def f4CoxeterWord : List (Fin Tag.F4.rank) := [0,1,2,3]

 theorem f4_backward_zero :
    (backwardRoot .F4 f4CoxeterWord (simpleRoot .F4 0)).val = ![-1,-1,-2,-2] := by
  rw [backward_root_value]
  ext i
  change Fin 4 at i
  fin_cases i <;> decide +kernel

 theorem f4_backward_three :
    (backwardRoot .F4 f4CoxeterWord (simpleRoot .F4 3)).val = Pi.single 2 1 := by
  rw [backward_root_value]
  decide +kernel

 theorem f4_weight_zero : backwardWeight .F4 f4CoxeterWord 2 (simpleRoot .F4 0)=0 := by
  simp only [backwardWeight,f4_backward_zero]
  change (∑ j : Fin 4, Tag.F4.cartan 2 j * (![-1,-1,-2,-2] : Fin 4 → ℤ) j) = 0
  decide +kernel

 theorem f4_weight_three : backwardWeight .F4 f4CoxeterWord 2 (simpleRoot .F4 3)=2 := by
  simp only [backwardWeight,f4_backward_three]
  change (∑ j : Fin 4, Tag.F4.cartan 2 j * (Pi.single (2 : Fin 4) 1 : Fin 4 → ℤ) j) = 2
  decide +kernel

 theorem f4_conjugate_fixes_zero (K : Type) [Field K] (t : Kˣ) (a : K) :
    (weylWord .F4 K f4CoxeterWord * torusElement .F4 K 2 t *
      (weylWord .F4 K f4CoxeterWord)⁻¹) * xElement 0 a *
      (weylWord .F4 K f4CoxeterWord * torusElement .F4 K 2 t *
        (weylWord .F4 K f4CoxeterWord)⁻¹)⁻¹ = xElement 0 a := by
  have h := conjugated_torus_scaling .F4 K f4CoxeterWord 2 t (simpleRoot .F4 0) a
  simpa only [f4_weight_zero,zpow_zero,Units.val_one,one_mul,eltElement_simpleRoot] using h

 theorem f4_conjugate_scales_three (K : Type) [Field K] (t : Kˣ) (a : K) :
    (weylWord .F4 K f4CoxeterWord * torusElement .F4 K 2 t *
      (weylWord .F4 K f4CoxeterWord)⁻¹) * xElement 3 a *
      (weylWord .F4 K f4CoxeterWord * torusElement .F4 K 2 t *
        (weylWord .F4 K f4CoxeterWord)⁻¹)⁻¹ = xElement 3 (((t^2 : Kˣ):K)*a) := by
  have h := conjugated_torus_scaling .F4 K f4CoxeterWord 2 t (simpleRoot .F4 3) a
  simpa only [f4_weight_three,zpow_ofNat,eltElement_simpleRoot] using h

end SymmetricSubgroupAsymptotics.NativeCoxeterTorusRootScaling
