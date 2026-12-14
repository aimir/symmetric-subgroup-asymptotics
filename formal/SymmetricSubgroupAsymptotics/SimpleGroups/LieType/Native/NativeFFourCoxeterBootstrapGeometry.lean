module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeCoxeterTorusRootScaling

@[expose] public section

/-! Literal full-Coxeter root and torus identities for the native F4 model. -/
set_option autoImplicit false
noncomputable section
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.F4.rank := ⟨by decide +kernel⟩
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.G2.rank := ⟨by decide +kernel⟩
namespace SymmetricSubgroupAsymptotics.NativeFFourCoxeterBootstrapGeometry
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open NativeCoxeterTorusRootScaling

 theorem forward_zero : rootWord .F4 f4CoxeterWord • simpleRoot .F4 0 = simpleRoot .F4 1 := by
  apply Subtype.ext
  rw [coe_smul_root]
  change rootWord .F4 f4CoxeterWord • _ = _
  rw [vector_word_action]
  decide +kernel
 theorem forward_two : rootWord .F4 f4CoxeterWord • simpleRoot .F4 2 = simpleRoot .F4 3 := by
  apply Subtype.ext
  rw [coe_smul_root]
  change rootWord .F4 f4CoxeterWord • _ = _
  rw [vector_word_action]
  decide +kernel
 theorem sixth_neg (i : Fin Tag.F4.rank) :
    (rootWord .F4 f4CoxeterWord)^6 • simpleRoot .F4 i = -simpleRoot .F4 i := by
  apply Subtype.ext
  rw [coe_smul_root,coe_neg_root]
  change (rootWord .F4 f4CoxeterWord)^6 • (Pi.single i 1 : Fin Tag.F4.rank → ℤ) = -Pi.single i 1
  simp only [pow_succ',pow_zero,mul_smul,one_smul,vector_word_action]
  change Fin 4 at i
  fin_cases i <;> decide +kernel
 theorem twice_weight_zero :
    backwardWeight .F4 (f4CoxeterWord++f4CoxeterWord) 2 (simpleRoot .F4 0) = -2 := by
  unfold backwardWeight
  rw [backward_root_value]
  decide +kernel

variable (K : Type) [Field K]

 theorem root_parameters_forward (τ : Tag) (ω : List (Fin τ.rank))
    (H : Subgroup (adjointGroup τ K)) (hw : weylWord τ K ω∈H) (α : Root τ)
    (hα : ∀ a : K, (rootOperatorFamily τ).eltElement α a∈H) :
    ∀ a : K, (rootOperatorFamily τ).eltElement (rootWord τ ω • α) a∈H := by
  obtain ⟨ε,hε,hp⟩ := exists_conj_prod_weylElement (K := K) ω α
  change ∀ c : K, weylWord τ K ω * (rootOperatorFamily τ).eltElement α c *
    (weylWord τ K ω)⁻¹ = (rootOperatorFamily τ).eltElement (rootWord τ ω • α) (ε*c) at hp
  intro a
  have he := hp (ε*a)
  have heps : ε*(ε*a)=a := by rcases hε with rfl | rfl <;> ring
  rw [heps] at he
  rw [← he]
  exact H.mul_mem (H.mul_mem hw (hα _)) (H.inv_mem hw)

 theorem root_parameters_backward (τ : Tag) (ω : List (Fin τ.rank))
    (H : Subgroup (adjointGroup τ K)) (hw : weylWord τ K ω∈H) (α : Root τ)
    (hα : ∀ a : K, (rootOperatorFamily τ).eltElement (rootWord τ ω • α) a∈H) :
    ∀ a : K, (rootOperatorFamily τ).eltElement α a∈H := by
  obtain ⟨ε,hε,hp⟩ := exists_conj_prod_weylElement (K := K) ω α
  change ∀ c : K, weylWord τ K ω * (rootOperatorFamily τ).eltElement α c *
    (weylWord τ K ω)⁻¹ = (rootOperatorFamily τ).eltElement (rootWord τ ω • α) (ε*c) at hp
  intro a
  have he : (rootOperatorFamily τ).eltElement α a =
      (weylWord τ K ω)⁻¹*(rootOperatorFamily τ).eltElement (rootWord τ ω • α) (ε*a)*
        weylWord τ K ω := by rw [← hp]; group
  rw [he]
  exact H.mul_mem (H.mul_mem (H.inv_mem hw) (hα _)) hw

 theorem root_parameters_power (τ : Tag) (ω : List (Fin τ.rank))
    (H : Subgroup (adjointGroup τ K)) (hw : weylWord τ K ω∈H)
    (α : Root τ) (hα : ∀ a : K, (rootOperatorFamily τ).eltElement α a∈H) (n : ℕ) :
    ∀ a : K, (rootOperatorFamily τ).eltElement ((rootWord τ ω)^n • α) a∈H := by
  induction n with
  | zero => simpa only [pow_zero,one_smul] using hα
  | succ n ih =>
    have hh := root_parameters_forward K τ ω H hw ((rootWord τ ω)^n • α) ih
    simpa only [pow_succ',mul_smul] using hh

private theorem word_normalizes_torus (τ : Tag) (ω : List (Fin τ.rank)) :
    ((weylWord τ K ω : adjointGroup τ K) : ModGL τ K) ∈
      Subgroup.normalizer ((torusGroup τ K : Subgroup (ModGL τ K)) : Set (ModGL τ K)) := by
  exact weylWord_mem_normalizer_torus τ K ω

 theorem inverse_and_double_tori_commute (t : Kˣ) :
    Commute
      (weylWord .F4 K (f4CoxeterWord++f4CoxeterWord)*torusElement .F4 K 2 t*
        (weylWord .F4 K (f4CoxeterWord++f4CoxeterWord))⁻¹)
      ((weylWord .F4 K f4CoxeterWord)⁻¹*torusElement .F4 K 2 t*
        weylWord .F4 K f4CoxeterWord) := by
  have hw := word_normalizes_torus K .F4 f4CoxeterWord
  have hw2 := word_normalizes_torus K .F4 (f4CoxeterWord++f4CoxeterWord)
  have ht := torusElt_mem_torusGroup (τ := .F4) (R := K) 2 t
  have h1 := (Subgroup.mem_normalizer_iff.mp hw2 _).mp ht
  have h2 := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hw) _).mp ht
  change _ * _ = _ * _
  apply Subtype.ext
  exact mul_comm_of_mem_diagonalGroup (torusGroup_le_diagonalGroup h1)
    (torusGroup_le_diagonalGroup h2)

 theorem inverse_torus_scale_zero (t : Kˣ) (a : K) :
    ((weylWord .F4 K f4CoxeterWord)⁻¹*torusElement .F4 K 2 t*
      weylWord .F4 K f4CoxeterWord)*xElement 0 a*
      ((weylWord .F4 K f4CoxeterWord)⁻¹*torusElement .F4 K 2 t*
        weylWord .F4 K f4CoxeterWord)⁻¹ =
    xElement 0 ((((t⁻¹ : Kˣ):K)^2)*a) := by
  let W := weylWord .F4 K f4CoxeterWord
  let T := torusElement .F4 K 2 t
  let k : K := (((t⁻¹ : Kˣ):K)^2)
  obtain ⟨ε,hε,hp⟩ := exists_conj_prod_weylElement (K := K) f4CoxeterWord (simpleRoot .F4 0)
  have hq (c : K) : W*xElement 0 c*W⁻¹=xElement 1 (ε*c) := by
    have hh := hp c
    change W * (rootOperatorFamily .F4).eltElement (simpleRoot .F4 0) c * W⁻¹ =
      (rootOperatorFamily .F4).eltElement (rootWord .F4 f4CoxeterWord • simpleRoot .F4 0) (ε*c) at hh
    simpa only [forward_zero,eltElement_simpleRoot] using hh
  have ht (c : K) : T*xElement 1 c*T⁻¹=xElement 1 (k*c) := by
    have hh := torusElement_conj_xElement (τ := .F4) 2 1 t c
    simpa only [T,k,show Tag.F4.cartan 2 1 = -2 by decide,zpow_neg,zpow_ofNat,
      ←inv_pow,Units.val_pow_eq_pow_val] using hh
  change (W⁻¹*T*W)*xElement 0 a*(W⁻¹*T*W)⁻¹ = xElement 0 (k*a)
  calc
    _ = W⁻¹*(T*(W*xElement 0 a*W⁻¹)*T⁻¹)*W := by group
    _ = W⁻¹*xElement 1 (k*(ε*a))*W := by rw [hq,ht]
    _ = W⁻¹*xElement 1 (ε*(k*a))*W := by
      have hscalar : k*(ε*a)=ε*(k*a) := by ring
      rw [hscalar]
    _ = xElement 0 (k*a) := by rw [←hq]; group

 theorem double_torus_scale_zero (t : Kˣ) (a : K) :
    (weylWord .F4 K (f4CoxeterWord++f4CoxeterWord)*torusElement .F4 K 2 t*
      (weylWord .F4 K (f4CoxeterWord++f4CoxeterWord))⁻¹)*xElement 0 a*
      (weylWord .F4 K (f4CoxeterWord++f4CoxeterWord)*torusElement .F4 K 2 t*
        (weylWord .F4 K (f4CoxeterWord++f4CoxeterWord))⁻¹)⁻¹ =
    xElement 0 ((((t⁻¹ : Kˣ):K)^2)*a) := by
  have h := conjugated_torus_scaling .F4 K (f4CoxeterWord++f4CoxeterWord) 2 t
    (simpleRoot .F4 0) a
  simpa only [twice_weight_zero,zpow_neg,zpow_ofNat,←inv_pow,
    Units.val_pow_eq_pow_val,eltElement_simpleRoot] using h

end SymmetricSubgroupAsymptotics.NativeFFourCoxeterBootstrapGeometry
