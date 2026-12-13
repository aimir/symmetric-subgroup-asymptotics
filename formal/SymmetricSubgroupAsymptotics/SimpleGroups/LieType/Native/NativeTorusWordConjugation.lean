module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeCoxeterTorusRootScaling

@[expose] public section

/-! Actual native torus words and their full root characters. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeTorusWordConjugation
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open NativeCoxeterTorusRootScaling
variable (τ : Tag) (K : Type) [Field K]

 def torusWord (p : List (Fin τ.rank × Kˣ)) : adjointGroup τ K :=
    (p.map (fun v => torusElement τ K v.1 v.2)).prod
 def character (p : List (Fin τ.rank × Kˣ)) (α : Root τ) : Kˣ :=
    (p.map (fun v => v.2 ^ (∑ j,τ.cartan v.1 j*α.val j))).prod

 theorem torusWord_scaling (p : List (Fin τ.rank × Kˣ)) (α : Root τ) (a : K) :
    torusWord τ K p*(rootOperatorFamily τ).eltElement α a*(torusWord τ K p)⁻¹ =
      (rootOperatorFamily τ).eltElement α (((character τ K p α):K)*a) := by
  induction p with
  | nil => simp only [torusWord,character,List.map_nil,List.prod_nil,one_mul,inv_one,mul_one,Units.val_one]
  | cons v p ih =>
    simp only [torusWord,List.map_cons,List.prod_cons]
    calc
      _ = torusElement τ K v.1 v.2*
          (torusWord τ K p*(rootOperatorFamily τ).eltElement α a*(torusWord τ K p)⁻¹)*
          (torusElement τ K v.1 v.2)⁻¹ := by
        dsimp only [torusWord]
        group
      _ = torusElement τ K v.1 v.2*(rootOperatorFamily τ).eltElement α
          (((character τ K p α):K)*a)*(torusElement τ K v.1 v.2)⁻¹ := by rw [ih]
      _ = _ := by
        rw [RootOperatorFamily.torusElement_mul_eltElement_mul_inv]
        simp only [character,List.map_cons,List.prod_cons,Units.val_mul,mul_assoc]

 theorem forward_scaling (p : List (Fin τ.rank × Kˣ)) (ω : List (Fin τ.rank))
    (α : Root τ) (a : K) :
    (weylWord τ K ω*torusWord τ K p*(weylWord τ K ω)⁻¹)*
      (rootOperatorFamily τ).eltElement α a*
      (weylWord τ K ω*torusWord τ K p*(weylWord τ K ω)⁻¹)⁻¹ =
    (rootOperatorFamily τ).eltElement α
      (((character τ K p (backwardRoot τ ω α)):K)*a) := by
  let β := backwardRoot τ ω α
  let U := weylWord τ K ω
  let S := torusWord τ K p
  let k : K := ((character τ K p β):K)
  obtain ⟨ε,hε,hp⟩ := exists_conj_prod_weylElement (K := K) ω β
  have hq (c : K) : U*(rootOperatorFamily τ).eltElement β c*U⁻¹=
      (rootOperatorFamily τ).eltElement α (ε*c) := by
    have hh := hp c
    change U*(rootOperatorFamily τ).eltElement β c*U⁻¹ =
      (rootOperatorFamily τ).eltElement (rootWord τ ω • ((rootWord τ ω)⁻¹ • α)) (ε*c) at hh
    simpa only [smul_inv_smul] using hh
  have he : U*(rootOperatorFamily τ).eltElement β (ε*a)*U⁻¹=
      (rootOperatorFamily τ).eltElement α a := by
    rw [hq]
    congr 1
    rcases hε with rfl | rfl <;> ring
  change (U*S*U⁻¹)*(rootOperatorFamily τ).eltElement α a*(U*S*U⁻¹)⁻¹ =
    (rootOperatorFamily τ).eltElement α (k*a)
  calc
    _ = U*(S*(rootOperatorFamily τ).eltElement β (ε*a)*S⁻¹)*U⁻¹ := by rw [←he]; group
    _ = U*(rootOperatorFamily τ).eltElement β (k*(ε*a))*U⁻¹ := by rw [torusWord_scaling]
    _ = (rootOperatorFamily τ).eltElement α (ε*(k*(ε*a))) := hq _
    _ = (rootOperatorFamily τ).eltElement α (k*a) := by
      congr 1
      rcases hε with rfl | rfl <;> ring

 theorem backward_scaling (p : List (Fin τ.rank × Kˣ)) (ω : List (Fin τ.rank))
    (α : Root τ) (a : K) :
    ((weylWord τ K ω)⁻¹*torusWord τ K p*weylWord τ K ω)*
      (rootOperatorFamily τ).eltElement α a*
      ((weylWord τ K ω)⁻¹*torusWord τ K p*weylWord τ K ω)⁻¹ =
    (rootOperatorFamily τ).eltElement α
      (((character τ K p (rootWord τ ω • α)):K)*a) := by
  let U := weylWord τ K ω
  let S := torusWord τ K p
  let γ := rootWord τ ω • α
  let k : K := ((character τ K p γ):K)
  obtain ⟨ε,hε,hp⟩ := exists_conj_prod_weylElement (K := K) ω α
  have hq (c : K) : U*(rootOperatorFamily τ).eltElement α c*U⁻¹=
      (rootOperatorFamily τ).eltElement γ (ε*c) := hp c
  change (U⁻¹*S*U)*(rootOperatorFamily τ).eltElement α a*(U⁻¹*S*U)⁻¹ =
    (rootOperatorFamily τ).eltElement α (k*a)
  calc
    _ = U⁻¹*(S*(U*(rootOperatorFamily τ).eltElement α a*U⁻¹)*S⁻¹)*U := by group
    _ = U⁻¹*(rootOperatorFamily τ).eltElement γ (k*(ε*a))*U := by rw [hq,torusWord_scaling]
    _ = U⁻¹*(rootOperatorFamily τ).eltElement γ (ε*(k*a))*U := by
      have hscalar : k*(ε*a)=ε*(k*a) := by ring
      rw [hscalar]
    _ = (rootOperatorFamily τ).eltElement α (k*a) := by rw [←hq]; group

 theorem torusWord_mem (p : List (Fin τ.rank × Kˣ)) :
    ((torusWord τ K p : adjointGroup τ K):ModGL τ K)∈torusGroup τ K := by
  have hcoe : ((torusWord τ K p : adjointGroup τ K):ModGL τ K) =
      (p.map (fun v => torusElt τ K v.1 v.2)).prod := by
    rw [torusWord,Subgroup.val_list_prod,List.map_map]
    congr 1
  rw [hcoe]
  apply list_prod_mem
  intro x hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  exact torusElt_mem_torusGroup v.1 v.2

private theorem word_normalizes (ω : List (Fin τ.rank)) :
    ((weylWord τ K ω : adjointGroup τ K):ModGL τ K)∈
      Subgroup.normalizer ((torusGroup τ K : Subgroup (ModGL τ K)):Set (ModGL τ K)) := by
  exact weylWord_mem_normalizer_torus τ K ω

 theorem forward_commute_base (p : List (Fin τ.rank × Kˣ)) (ω : List (Fin τ.rank)) :
    Commute (weylWord τ K ω*torusWord τ K p*(weylWord τ K ω)⁻¹) (torusWord τ K p) := by
  have ht := torusWord_mem τ K p
  have hf := (Subgroup.mem_normalizer_iff.mp (word_normalizes τ K ω) _).mp ht
  change _*_=_*_
  apply Subtype.ext
  exact mul_comm_of_mem_diagonalGroup (torusGroup_le_diagonalGroup hf) (torusGroup_le_diagonalGroup ht)

 theorem forward_commute_backward (p : List (Fin τ.rank × Kˣ)) (ω : List (Fin τ.rank)) :
    Commute (weylWord τ K ω*torusWord τ K p*(weylWord τ K ω)⁻¹)
      ((weylWord τ K ω)⁻¹*torusWord τ K p*weylWord τ K ω) := by
  have ht := torusWord_mem τ K p
  have hw := word_normalizes τ K ω
  have hf := (Subgroup.mem_normalizer_iff.mp hw _).mp ht
  have hb := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hw) _).mp ht
  change _*_=_*_
  apply Subtype.ext
  exact mul_comm_of_mem_diagonalGroup (torusGroup_le_diagonalGroup hf) (torusGroup_le_diagonalGroup hb)

end SymmetricSubgroupAsymptotics.NativeTorusWordConjugation
