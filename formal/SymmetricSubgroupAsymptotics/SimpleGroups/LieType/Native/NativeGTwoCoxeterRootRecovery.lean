module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeGTwoCoxeterConjugation
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGUnequalTwoRootExtraction
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDGenerationScalarFilter

@[expose] public section

set_option autoImplicit false
noncomputable section
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.G2.rank := ⟨by decide +kernel⟩
namespace SymmetricSubgroupAsymptotics.NativeGTwoCoxeterRootRecovery
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open NativeCoxeterTorusRootScaling NativeGTwoCoxeterGeometry NativeGTwoCoxeterConjugation
variable (K : Type) [Field K] [Finite K]

 def seed : adjointGroup .G2 K := R K shortRoot 1*R K longRoot 1*W K
 def candidate (t : Kˣ) : Subgroup (adjointGroup .G2 K) :=
    Subgroup.closure ({T K t,seed K} : Set (adjointGroup .G2 K))

 theorem root_commute (a b : K) : Commute (R K shortRoot a) (R K longRoot b) := by
  have hc := commContained_pos K shortRoot longRoot
    (by change (0 : ℤ) < ∑ j : Fin 2, (Pi.single (1 : Fin 2) 1 : Fin 2 → ℤ) j; decide +kernel)
    (by change (0 : ℤ) < ∑ j : Fin 2, (![1,3] : Fin 2 → ℤ) j; decide +kernel)
    (by intro he; have hv := congrArg (fun β : Root .G2 => β.val 0) he; change (0 : ℤ) = 1 at hv; omega)
  have hmax : ∀ v∈rootFinset .G2, v 1≤3 := by decide +kernel
  have hnone (γ : Root .G2) : ¬∃ a b : ℕ, 1≤a ∧ 1≤b ∧
      γ.val=a•shortRoot.val+b•longRoot.val := by
    rintro ⟨a,b,ha,hb,he⟩
    have hm := hmax γ.val (mem_rootFinset.mpr γ.property)
    have h1 := congrFun he 1
    change γ.val (1 : Fin Tag.G2.rank) = a • (1 : ℤ) + b • (3 : ℤ) at h1
    simp only [nsmul_eq_mul] at h1
    omega
  have hz : (⨆ (γ : Root .G2) (_ : ∃ a b : ℕ, 1≤a ∧ 1≤b ∧
      γ.val=a•shortRoot.val+b•longRoot.val), (rootOperatorFamily .G2).rootSubgroup K γ) = ⊥ := by
    apply iSup_eq_bot.mpr
    intro γ
    apply iSup_eq_bot.mpr
    intro h
    exact (hnone γ h).elim
  have hm := (RootOperatorFamily.commContained_iff (F := rootOperatorFamily .G2)
    (K := K) (α := shortRoot) (β := longRoot)).mp hc a b
  rw [hz] at hm
  have he := Subgroup.mem_bot.mp hm
  change R K shortRoot a*R K longRoot b*(R K shortRoot a)⁻¹*(R K longRoot b)⁻¹ = 1 at he
  change R K shortRoot a*R K longRoot b=R K longRoot b*R K shortRoot a
  calc
    _ = (R K shortRoot a*R K longRoot b*(R K shortRoot a)⁻¹*(R K longRoot b)⁻¹)*
      R K longRoot b*R K shortRoot a := by group
    _ = _ := by rw [he,one_mul]

 theorem T_fixes_short (t : Kˣ) (a : K) :
    T K t*R K shortRoot a*(T K t)⁻¹=R K shortRoot a := by
  simpa only [show shortRoot.val 0=0 by rfl,zpow_zero,Units.val_one,one_mul] using
    T_scaling K t shortRoot a

 theorem T_scales_long (t : Kˣ) (a : K) :
    T K t*R K longRoot a*(T K t)⁻¹=R K longRoot ((t:K)*a) := by
  simpa only [show longRoot.val 0=1 by rfl,zpow_one] using T_scaling K t longRoot a

 theorem all_long_root_mem (hq : 3≤Nat.card K) (t : Kˣ)
    (ht : ∀ u : Kˣ,u∈Subgroup.zpowers t) : ∀ a : K, R K longRoot a∈candidate K t := by
  have ht1 : (t:K)≠1 := CFSGOrthogonalDGenerationScalarFilter.primitive_ne_one hq t ht
  have hi1 : ((t⁻¹ : Kˣ):K)≠1 := by
    intro h
    have hh : t⁻¹=1 := Units.ext h
    exact ht1 (congrArg Units.val (inv_eq_one.mp hh))
  have hsa (a : K) : (W K*T K t*(W K)⁻¹)*R K shortRoot a*
      (W K*T K t*(W K)⁻¹)⁻¹=R K shortRoot (((t⁻¹ : Kˣ):K)*a) := by
    have hv : (backwardRoot .G2 word shortRoot).val 0 = -1 := by
      rw [backward_short]
      rfl
    simpa only [hv,zpow_neg_one] using forward_T_scaling K t shortRoot a
  have hsb (a : K) : (W K*T K t*(W K)⁻¹)*R K longRoot a*
      (W K*T K t*(W K)⁻¹)⁻¹=R K longRoot (((t⁻¹ : Kˣ):K)*a) := by
    have hv : (backwardRoot .G2 word longRoot).val 0 = -1 := by
      rw [backward_long]
      rfl
    simpa only [hv,zpow_neg_one] using forward_T_scaling K t longRoot a
  exact CFSGUnequalTwoRootExtraction.all_second_parameters
    (R K shortRoot) (R K longRoot)
    ((rootOperatorFamily .G2).eltElement_add shortRoot)
    ((rootOperatorFamily .G2).eltElement_zero shortRoot)
    ((rootOperatorFamily .G2).eltElement_add longRoot)
    ((rootOperatorFamily .G2).eltElement_zero longRoot)
    (root_commute K) (T K t) (W K) t (((t⁻¹ : Kˣ):K)) (((t⁻¹ : Kˣ):K))
    ht ht1 hi1 (T_fixes_short K t) (T_scales_long K t) hsa hsb
    (conjugate_T_commute K t) (candidate K t)
    (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp [seed]))

 theorem cleaned_mem (hq : 3≤Nat.card K) (t : Kˣ)
    (ht : ∀ u : Kˣ,u∈Subgroup.zpowers t) :
    R K shortRoot 1*W K∈candidate K t :=
  CFSGOrthogonalDGenerationScalarFilter.cleaned_word_mem
    (R K shortRoot) (R K longRoot) (root_commute K 1 1) (W K) (candidate K t)
    (all_long_root_mem K hq t ht 1) (Subgroup.subset_closure (by simp [seed]))

 theorem inverse_torus_mem (hq : 3≤Nat.card K) (t : Kˣ)
    (ht : ∀ u : Kˣ,u∈Subgroup.zpowers t) :
    (W K)⁻¹*T K t*W K∈candidate K t := by
  have hc : T K t*R K shortRoot 1=R K shortRoot 1*T K t := by
    have hh := T_fixes_short K t 1
    calc
      _ = (T K t*R K shortRoot 1*(T K t)⁻¹)*T K t := by group
      _ = _ := by rw [hh]
  have he : (R K shortRoot 1*W K)⁻¹*T K t*(R K shortRoot 1*W K)=
      (W K)⁻¹*T K t*W K := by
    have h : (R K shortRoot 1)⁻¹*T K t*R K shortRoot 1=T K t := by
      calc
        _ = (R K shortRoot 1)⁻¹*(T K t*R K shortRoot 1) := by group
        _ = _ := by rw [hc]; group
    calc
      _ = (W K)⁻¹*((R K shortRoot 1)⁻¹*T K t*R K shortRoot 1)*W K := by group
      _ = _ := by rw [h]
  have hy := cleaned_mem K hq t ht
  have hT : T K t ∈ candidate K t := Subgroup.subset_closure (by simp)
  have hh : (R K shortRoot 1*W K)⁻¹*T K t*(R K shortRoot 1*W K) ∈ candidate K t :=
    (candidate K t).mul_mem ((candidate K t).mul_mem ((candidate K t).inv_mem hy) hT) hy
  rw [he] at hh
  exact hh

end SymmetricSubgroupAsymptotics.NativeGTwoCoxeterRootRecovery
