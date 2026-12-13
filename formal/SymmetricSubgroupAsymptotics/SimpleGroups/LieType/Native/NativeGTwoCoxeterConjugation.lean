module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeGTwoCoxeterGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
local instance : NeZero CFSG.Blueprint.Chevalley.Tag.G2.rank := ⟨by decide +kernel⟩
namespace SymmetricSubgroupAsymptotics.NativeGTwoCoxeterConjugation
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open NativeCoxeterTorusRootScaling NativeGTwoCoxeterGeometry
variable (K : Type) [Field K]

 theorem forward_T_scaling (t : Kˣ) (α : Root .G2) (a : K) :
    (W K*T K t*(W K)⁻¹)*R K α a*(W K*T K t*(W K)⁻¹)⁻¹ =
    R K α (((t^(backwardRoot .G2 word α).val 0 : Kˣ):K)*a) := by
  let β := backwardRoot .G2 word α
  let k : K := ((t^β.val 0 : Kˣ):K)
  obtain ⟨ε,hε,hp⟩ := exists_conj_prod_weylElement (K := K) word β
  have hq (c : K) : W K*R K β c*(W K)⁻¹=R K α (ε*c) := by
    have hh := hp c
    change W K*R K β c*(W K)⁻¹ =
      R K (rootWord .G2 word • ((rootWord .G2 word)⁻¹ • α)) (ε*c) at hh
    simpa only [smul_inv_smul] using hh
  have he : W K*R K β (ε*a)*(W K)⁻¹=R K α a := by
    rw [hq]
    congr 1
    rcases hε with rfl | rfl <;> ring
  calc
    _ = W K*(T K t*R K β (ε*a)*(T K t)⁻¹)*(W K)⁻¹ := by rw [←he]; group
    _ = W K*R K β (k*(ε*a))*(W K)⁻¹ := by rw [T_scaling]
    _ = R K α (ε*(k*(ε*a))) := hq _
    _ = R K α (k*a) := by congr 1; rcases hε with rfl | rfl <;> ring

 theorem backward_T_scaling (t : Kˣ) (α : Root .G2) (a : K) :
    ((W K)⁻¹*T K t*W K)*R K α a*((W K)⁻¹*T K t*W K)⁻¹ =
    R K α (((t^(rootWord .G2 word • α).val 0 : Kˣ):K)*a) := by
  let γ := rootWord .G2 word • α
  let k : K := ((t^γ.val 0 : Kˣ):K)
  obtain ⟨ε,hε,hp⟩ := exists_conj_prod_weylElement (K := K) word α
  have hq (c : K) : W K*R K α c*(W K)⁻¹=R K γ (ε*c) := hp c
  calc
    _ = (W K)⁻¹*(T K t*(W K*R K α a*(W K)⁻¹)*(T K t)⁻¹)*W K := by group
    _ = (W K)⁻¹*R K γ (k*(ε*a))*W K := by rw [hq,T_scaling]
    _ = (W K)⁻¹*R K γ (ε*(k*a))*W K := by
      have hscalar : k*(ε*a)=ε*(k*a) := by ring
      rw [hscalar]
    _ = R K α (k*a) := by rw [←hq]; group

 theorem conjugate_tori_commute (t : Kˣ) :
    Commute (W K*T K t*(W K)⁻¹) ((W K)⁻¹*T K t*W K) := by
  have hw : ((W K : adjointGroup .G2 K) : ModGL .G2 K)∈
      Subgroup.normalizer ((torusGroup .G2 K : Subgroup (ModGL .G2 K)):Set (ModGL .G2 K)) := by
    exact weylWord_mem_normalizer_torus .G2 K word
  have ht : ((T K t : adjointGroup .G2 K):ModGL .G2 K)∈torusGroup .G2 K := by
    exact (torusGroup .G2 K).mul_mem (torusElt_mem_torusGroup 0 (t^2)) (torusElt_mem_torusGroup 1 t)
  have hf := (Subgroup.mem_normalizer_iff.mp hw _).mp ht
  have hb := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hw) _).mp ht
  change _*_=_*_
  apply Subtype.ext
  exact mul_comm_of_mem_diagonalGroup (torusGroup_le_diagonalGroup hf)
    (torusGroup_le_diagonalGroup hb)
 theorem conjugate_T_commute (t : Kˣ) :
    Commute (W K*T K t*(W K)⁻¹) (T K t) := by
  have hw : ((W K : adjointGroup .G2 K) : ModGL .G2 K)∈
      Subgroup.normalizer ((torusGroup .G2 K : Subgroup (ModGL .G2 K)):Set (ModGL .G2 K)) := by
    exact weylWord_mem_normalizer_torus .G2 K word
  have ht : ((T K t : adjointGroup .G2 K):ModGL .G2 K)∈torusGroup .G2 K := by
    exact (torusGroup .G2 K).mul_mem (torusElt_mem_torusGroup 0 (t^2)) (torusElt_mem_torusGroup 1 t)
  have hf := (Subgroup.mem_normalizer_iff.mp hw _).mp ht
  change _*_=_*_
  apply Subtype.ext
  exact mul_comm_of_mem_diagonalGroup (torusGroup_le_diagonalGroup hf)
    (torusGroup_le_diagonalGroup ht)


end SymmetricSubgroupAsymptotics.NativeGTwoCoxeterConjugation
