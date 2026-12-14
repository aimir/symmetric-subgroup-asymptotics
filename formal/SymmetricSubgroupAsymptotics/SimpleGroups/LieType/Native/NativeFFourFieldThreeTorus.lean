module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeTorusWordConjugation
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFFourCoxeterBootstrapGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.F4.rank := ⟨by decide +kernel⟩
namespace SymmetricSubgroupAsymptotics.NativeFFourFieldThreeTorus
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open NativeCoxeterTorusRootScaling NativeFFourCoxeterBootstrapGeometry NativeTorusWordConjugation
variable (K : Type) [Field K]

 def parameters (t : Kˣ) : List (Fin Tag.F4.rank × Kˣ) := [(0,t),(2,t),(3,t)]
 def T (t : Kˣ) : adjointGroup .F4 K := torusWord .F4 K (parameters K t)
 def W : adjointGroup .F4 K := weylWord .F4 K f4CoxeterWord

 theorem character_formula (t : Kˣ) (α : Root .F4) :
    character .F4 K (parameters K t) α = t^(2*α.val 0-3*α.val 1+α.val 2+α.val 3) := by
  simp only [character,parameters,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [←zpow_add,←zpow_add]
  congr 1
  rw [←add_assoc]
  change (∑ j : Fin 4, Tag.F4.cartan 0 j*α.val j) +
    (∑ j : Fin 4, Tag.F4.cartan 2 j*α.val j) +
    (∑ j : Fin 4, Tag.F4.cartan 3 j*α.val j) =
    2*α.val 0-3*α.val 1+α.val 2+α.val 3
  simp only [Fin.sum_univ_succ]
  change (2*α.val 0+((-1)*α.val 1+(0*α.val 2+(0*α.val 3+0)))) +
    (0*α.val 0+((-2)*α.val 1+(2*α.val 2+((-1)*α.val 3+0)))) +
    (0*α.val 0+(0*α.val 1+((-1)*α.val 2+(2*α.val 3+0)))) =
    2*α.val 0-3*α.val 1+α.val 2+α.val 3
  ring

 theorem inverse_cube_eq (t : Kˣ) (ht : t^2=1) : t^(-3:ℤ)=t := by
  have hi : t⁻¹=t := by
    calc
      _ = t⁻¹*(t*t) := by rw [←pow_two,ht,mul_one]
      _ = t := by group
  have hc : t^3=t := by rw [show (3:ℕ)=2+1 by decide,pow_succ,ht,one_mul]
  rw [zpow_neg,zpow_ofNat,hc,hi]

 theorem fixes_first (t : Kˣ) (ht : t^2=1) (a : K) :
    T K t*xElement 0 a*(T K t)⁻¹=xElement 0 a := by
  have h := torusWord_scaling .F4 K (parameters K t) (simpleRoot .F4 0) a
  have hc : character .F4 K (parameters K t) (simpleRoot .F4 0)=1 := by
    rw [character_formula]
    change t^(2 : ℤ)=1
    simpa only [zpow_ofNat] using ht
  simpa only [T,hc,Units.val_one,one_mul,eltElement_simpleRoot] using h

 theorem scales_last (t : Kˣ) (a : K) :
    T K t*xElement 3 a*(T K t)⁻¹=xElement 3 ((t:K)*a) := by
  have h := torusWord_scaling .F4 K (parameters K t) (simpleRoot .F4 3) a
  have hc : character .F4 K (parameters K t) (simpleRoot .F4 3)=t := by
    rw [character_formula]
    norm_num [simpleRoot,Pi.single_apply]
  simpa only [T,hc,eltElement_simpleRoot] using h

 theorem forward_first (t : Kˣ) (ht : t^2=1) (a : K) :
    (W K*T K t*(W K)⁻¹)*xElement 0 a*(W K*T K t*(W K)⁻¹)⁻¹=xElement 0 ((t:K)*a) := by
  have h := forward_scaling .F4 K (parameters K t) f4CoxeterWord (simpleRoot .F4 0) a
  have hc : character .F4 K (parameters K t) (backwardRoot .F4 f4CoxeterWord (simpleRoot .F4 0))=t := by
    rw [character_formula,f4_backward_zero]
    change t^(-3:ℤ)=t
    exact inverse_cube_eq K t ht
  simpa only [W,T,hc,eltElement_simpleRoot] using h

 theorem forward_last (t : Kˣ) (a : K) :
    (W K*T K t*(W K)⁻¹)*xElement 3 a*(W K*T K t*(W K)⁻¹)⁻¹=xElement 3 ((t:K)*a) := by
  have h := forward_scaling .F4 K (parameters K t) f4CoxeterWord (simpleRoot .F4 3) a
  have hc : character .F4 K (parameters K t) (backwardRoot .F4 f4CoxeterWord (simpleRoot .F4 3))=t := by
    rw [character_formula,f4_backward_three]
    norm_num [Pi.single_apply]
  simpa only [W,T,hc,eltElement_simpleRoot] using h

 theorem backward_first (t : Kˣ) (ht : t^2=1) (a : K) :
    ((W K)⁻¹*T K t*W K)*xElement 0 a*((W K)⁻¹*T K t*W K)⁻¹=xElement 0 ((t:K)*a) := by
  have h := backward_scaling .F4 K (parameters K t) f4CoxeterWord (simpleRoot .F4 0) a
  have hc : character .F4 K (parameters K t) (rootWord .F4 f4CoxeterWord • simpleRoot .F4 0)=t := by
    rw [forward_zero,character_formula]
    change t^(-3:ℤ)=t
    exact inverse_cube_eq K t ht
  simpa only [W,T,hc,eltElement_simpleRoot] using h

end SymmetricSubgroupAsymptotics.NativeFFourFieldThreeTorus
