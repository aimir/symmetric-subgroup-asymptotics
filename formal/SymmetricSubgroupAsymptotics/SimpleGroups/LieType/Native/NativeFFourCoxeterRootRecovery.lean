module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGUnequalTwoRootExtraction
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeCoxeterTorusRootScaling
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDGenerationScalarFilter
public import CFSG.LieType.Chevalley.LangStronglyOrthogonalCommute

@[expose] public section

/-! Full field recovery in an explicit TWO-generated native F4 subgroup.
This is not a claim that the subgroup is already the whole native group. -/
set_option autoImplicit false
noncomputable section
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.F4.rank := ⟨by decide +kernel⟩
namespace SymmetricSubgroupAsymptotics.NativeFFourCoxeterRootRecovery
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open NativeCoxeterTorusRootScaling
variable (K : Type) [Field K] [Finite K]

 def torusSeed (t : Kˣ) : adjointGroup .F4 K := torusElement .F4 K 2 t
 def coxeterSeed : adjointGroup .F4 K :=
    xElement 0 1 * xElement 3 1 * weylWord .F4 K f4CoxeterWord
 def candidate (t : Kˣ) : Subgroup (adjointGroup .F4 K) :=
    Subgroup.closure ({torusSeed K t,coxeterSeed K} : Set (adjointGroup .F4 K))

private theorem root_commute (a b : K) :
    Commute (xElement (τ := .F4) 0 a) (xElement 3 b) := by
  change xElement (τ := .F4) 0 a*xElement 3 b=xElement 3 b*xElement 0 a
  apply Subtype.ext
  change xUnit .F4 K 0 a*xUnit .F4 K 3 b = xUnit .F4 K 3 b*xUnit .F4 K 0 a
  simpa only [pinnedX_single] using
    pinnedX_commute_of_iform_eq_zero K (isRoot_single .F4 0) (isRoot_single .F4 3)
      (by decide +kernel) (by rw [← mem_rootFinset]; decide +kernel) a b

 theorem all_last_root_mem_candidate (hq : 4 ≤ Nat.card K) (t : Kˣ)
    (ht : ∀ u : Kˣ, u ∈ Subgroup.zpowers t) :
    ∀ a : K, xElement (τ := .F4) 3 a ∈ candidate K t := by
  have ht1 : (t : K) ≠ 1 :=
    CFSGOrthogonalDGenerationScalarFilter.primitive_ne_one (by omega) t ht
  have hi1 : ((t⁻¹ : Kˣ) : K) ≠ 1 := by
    intro h
    have hi : t⁻¹=1 := Units.ext h
    have hh : t=1 := inv_eq_one.mp hi
    exact ht1 (congrArg Units.val hh)
  have ht2 : ((t^2 : Kˣ) : K) ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one (Units.ext h : t^2=1)
    rw [orderOf_eq_card_of_forall_mem_zpowers ht,Nat.card_units] at hd
    have hh := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have htinv : ∀ u : Kˣ, u ∈ Subgroup.zpowers (t⁻¹) := by
    intro u
    simpa only [Subgroup.zpowers_inv] using ht u
  have hfix (a : K) : torusSeed K t*xElement 0 a*(torusSeed K t)⁻¹=xElement 0 a := by
    have h := torusElement_conj_xElement (τ := .F4) 2 0 t a
    simpa only [torusSeed,show Tag.F4.cartan 2 0=0 by decide,zpow_zero,
      Units.val_one,one_mul] using h
  have hscale (a : K) : torusSeed K t*xElement 3 a*(torusSeed K t)⁻¹=
      xElement 3 (((t⁻¹ : Kˣ):K)*a) := by
    have h := torusElement_conj_xElement (τ := .F4) 2 3 t a
    simpa only [torusSeed,show Tag.F4.cartan 2 3 = -1 by decide,zpow_neg_one] using h
  exact CFSGUnequalTwoRootExtraction.all_second_parameters
    (fun a => xElement (τ := .F4) 0 a) (fun a => xElement (τ := .F4) 3 a)
    (xElement_add 0) (xElement_zero 0) (xElement_add 3) (xElement_zero 3)
    (root_commute K) (torusSeed K t) (weylWord .F4 K f4CoxeterWord)
    t⁻¹ 1 ((t^2 : Kˣ):K) htinv hi1 ht2 hfix hscale
    (fun a => by simpa only [torusSeed,one_mul] using f4_conjugate_fixes_zero K t a)
    (f4_conjugate_scales_three K t)
    (conjugated_torus_commute .F4 K f4CoxeterWord 2 t)
    (candidate K t) (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp [coxeterSeed]))

 theorem cleaned_coxeter_mem_candidate (hq : 4 ≤ Nat.card K) (t : Kˣ)
    (ht : ∀ u : Kˣ, u ∈ Subgroup.zpowers t) :
    xElement (τ := .F4) 0 1 * weylWord .F4 K f4CoxeterWord ∈ candidate K t := by
  exact CFSGOrthogonalDGenerationScalarFilter.cleaned_word_mem
    (fun a => xElement (τ := .F4) 0 a) (fun a => xElement (τ := .F4) 3 a)
    (root_commute K 1 1) (weylWord .F4 K f4CoxeterWord) (candidate K t)
    (all_last_root_mem_candidate K hq t ht 1)
    (Subgroup.subset_closure (by simp [coxeterSeed]))

 theorem inverse_conjugate_torus_mem_candidate (hq : 4 ≤ Nat.card K) (t : Kˣ)
    (ht : ∀ u : Kˣ, u ∈ Subgroup.zpowers t) :
    (weylWord .F4 K f4CoxeterWord)⁻¹ * torusSeed K t *
      weylWord .F4 K f4CoxeterWord ∈ candidate K t := by
  let A : adjointGroup .F4 K := xElement 0 1
  let W := weylWord .F4 K f4CoxeterWord
  let T := torusSeed K t
  have hc : T*A=A*T := by
    have hf := torusElement_conj_xElement (τ := .F4) (K := K) 2 0 t 1
    have hf' : T*A*T⁻¹=A := by
      simpa only [T,A,torusSeed,show Tag.F4.cartan 2 0=0 by decide,zpow_zero,
        Units.val_one,one_mul] using hf
    calc
      _ = (T*A*T⁻¹)*T := by group
      _ = A*T := by rw [hf']
  have ha : A⁻¹*T*A=T := by
    calc
      _ = A⁻¹*(T*A) := by group
      _ = A⁻¹*(A*T) := by rw [hc]
      _ = T := by group
  have he : (A*W)⁻¹*T*(A*W)=W⁻¹*T*W := by
    calc
      _ = W⁻¹*(A⁻¹*T*A)*W := by group
      _ = W⁻¹*T*W := by rw [ha]
  have hy := cleaned_coxeter_mem_candidate K hq t ht
  have hh : T ∈ candidate K t := Subgroup.subset_closure (by simp [T])
  rw [← he]
  exact (candidate K t).mul_mem ((candidate K t).mul_mem
    ((candidate K t).inv_mem hy) hh) hy

end SymmetricSubgroupAsymptotics.NativeFFourCoxeterRootRecovery
