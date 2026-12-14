module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeCoxeterTorusRootScaling
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeFFourCoxeterBootstrapGeometry

@[expose] public section

/-! The short-first G2 pair has primitive (not cubic) recovered parameters. -/
set_option autoImplicit false
noncomputable section
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.F4.rank := ⟨by decide +kernel⟩
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.G2.rank := ⟨by decide +kernel⟩
namespace SymmetricSubgroupAsymptotics.NativeGTwoCoxeterGeometry
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open NativeCoxeterTorusRootScaling

 def word : List (Fin Tag.G2.rank) := [1,0]
 def longRoot : Root .G2 := ⟨![1,3],by
    let β : Root .G2 := rootWord .G2 word • -simpleRoot .G2 0
    have hb : β.val = ![1,3] := by
      change (rootWord .G2 word • -simpleRoot .G2 0).val = ![1,3]
      rw [coe_smul_root,vector_word_action]
      ext i
      change Fin 2 at i
      fin_cases i <;> decide +kernel
    exact hb ▸ β.property⟩
 def shortRoot : Root .G2 := simpleRoot .G2 1
 def T (K : Type) [Field K] (t : Kˣ) : adjointGroup .G2 K :=
    torusElement .G2 K 0 (t^2)*torusElement .G2 K 1 t
 def W (K : Type) [Field K] : adjointGroup .G2 K := weylWord .G2 K word
 def R (K : Type) [Field K] (α : Root .G2) (a : K) : adjointGroup .G2 K :=
    (rootOperatorFamily .G2).eltElement α a

 theorem backward_short :
    (backwardRoot .G2 word shortRoot).val = ![-1,-1] := by
  rw [backward_root_value]
  ext i
  change Fin 2 at i
  fin_cases i <;> decide +kernel
 theorem backward_long : backwardRoot .G2 word longRoot = -simpleRoot .G2 0 := by
  apply Subtype.ext
  rw [backward_root_value]
  ext i
  change Fin 2 at i
  fin_cases i <;> decide +kernel
 theorem forward_short :
    (rootWord .G2 word • shortRoot).val = ![1,2] := by
  rw [coe_smul_root,vector_word_action]
  ext i
  change Fin 2 at i
  fin_cases i <;> decide +kernel
private theorem reflect_zero_vector (v : Fin Tag.G2.rank → ℤ) :
    reflect .G2 0 v = ![-v 0+v 1,v 1] := by
  ext i
  change Fin 2 at i
  fin_cases i
  · change v 0-(∑ j : Fin 2, Tag.G2.cartan 0 j*v j)*1 = -v 0+v 1
    rw [Fin.sum_univ_two]
    change v 0-(2*v 0+(-1)*v 1)*1 = -v 0+v 1
    ring
  · change v 1-(∑ j : Fin 2, Tag.G2.cartan 0 j*v j)*0 = v 1
    ring

private theorem reflect_one_vector (v : Fin Tag.G2.rank → ℤ) :
    reflect .G2 1 v = ![v 0,3*v 0-v 1] := by
  ext i
  change Fin 2 at i
  fin_cases i
  · change v 0-(∑ j : Fin 2, Tag.G2.cartan 1 j*v j)*0 = v 0
    ring
  · change v 1-(∑ j : Fin 2, Tag.G2.cartan 1 j*v j)*1 = 3*v 0-v 1
    rw [Fin.sum_univ_two]
    change v 1-((-3)*v 0+2*v 1)*1 = 3*v 0-v 1
    ring

 theorem word_coordinate_zero (v : Fin Tag.G2.rank → ℤ) :
    (rootWord .G2 word • v) 0 = -v 0+v 1 := by
  rw [vector_word_action]
  change (reflect .G2 1 (reflect .G2 0 v)) 0 = -v 0+v 1
  rw [reflect_one_vector,reflect_zero_vector]
  change -v 0+v 1 = -v 0+v 1
  rfl

 theorem word_coordinate_one (v : Fin Tag.G2.rank → ℤ) :
    (rootWord .G2 word • v) 1 = -3*v 0+2*v 1 := by
  rw [vector_word_action]
  change (reflect .G2 1 (reflect .G2 0 v)) 1 = -3*v 0+2*v 1
  rw [reflect_one_vector,reflect_zero_vector]
  change 3*(-v 0+v 1)-v 1 = -3*v 0+2*v 1
  ring

 theorem third_neg (α : Root .G2) : (rootWord .G2 word)^3 • α = -α := by
  have hv (v : Fin Tag.G2.rank → ℤ) : (rootWord .G2 word)^3 • v = -v := by
    simp only [pow_succ',pow_zero,mul_smul,one_smul]
    ext i
    change Fin 2 at i
    fin_cases i
    · change (rootWord .G2 word • rootWord .G2 word • rootWord .G2 word • v) (0 : Fin Tag.G2.rank) = -v 0
      simp only [word_coordinate_zero,word_coordinate_one]
      ring
    · change (rootWord .G2 word • rootWord .G2 word • rootWord .G2 word • v) (1 : Fin Tag.G2.rank) = -v 1
      simp only [word_coordinate_zero,word_coordinate_one]
      ring
  apply Subtype.ext
  rw [coe_smul_root,coe_neg_root]
  exact hv α.val

 theorem T_scaling (K : Type) [Field K] (t : Kˣ) (α : Root .G2) (a : K) :
    T K t*R K α a*(T K t)⁻¹ = R K α (((t^α.val 0 : Kˣ):K)*a) := by
  let m : ℤ := ∑ j, Tag.G2.cartan 0 j*α.val j
  let n : ℤ := ∑ j, Tag.G2.cartan 1 j*α.val j
  have hm : 2*m+n=α.val 0 := by
    change 2*(∑ j : Fin 2, Tag.G2.cartan 0 j*α.val j) +
      (∑ j : Fin 2, Tag.G2.cartan 1 j*α.val j) = α.val 0
    rw [Fin.sum_univ_two,Fin.sum_univ_two]
    change 2*(2*α.val 0 + (-1)*α.val 1) + ((-3)*α.val 0+2*α.val 1) = α.val 0
    ring
  have hu : (t^2)^m*t^n=t^(α.val 0) := by
    change (t^(2:ℤ))^m*t^n=t^(α.val 0)
    rw [←zpow_mul,←zpow_add,hm]
  change (torusElement .G2 K 0 (t^2)*torusElement .G2 K 1 t)*
    (rootOperatorFamily .G2).eltElement α a*
    (torusElement .G2 K 0 (t^2)*torusElement .G2 K 1 t)⁻¹ = _
  calc
    _ = torusElement .G2 K 0 (t^2)*
        (torusElement .G2 K 1 t*(rootOperatorFamily .G2).eltElement α a*
          (torusElement .G2 K 1 t)⁻¹)*(torusElement .G2 K 0 (t^2))⁻¹ := by group
    _ = (rootOperatorFamily .G2).eltElement α
        (((((t^2)^m : Kˣ):K))*((((t^n : Kˣ):K))*a)) := by
      rw [RootOperatorFamily.torusElement_mul_eltElement_mul_inv,
        RootOperatorFamily.torusElement_mul_eltElement_mul_inv]
    _ = R K α (((t^α.val 0 : Kˣ):K)*a) := by
      congr 1
      rw [←mul_assoc,←Units.val_mul,hu]

end SymmetricSubgroupAsymptotics.NativeGTwoCoxeterGeometry
