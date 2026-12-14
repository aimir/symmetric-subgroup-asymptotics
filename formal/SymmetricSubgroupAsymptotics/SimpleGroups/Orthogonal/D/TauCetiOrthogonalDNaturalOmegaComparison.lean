import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.TauCetiOrthogonalDNaturalRootCoordinates
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCenterQuotientEquiv
import CFSG.ClassicalGroups.Orthogonal.Simple
import CFSG.LieType.Universal.SpinOmega.Center

/-! The actual natural D elementary subgroup is the native Omega matrix
group. The reverse inclusion is proved from the FOUR literal simple Eichler
lines. This is independent of the old projective Serre model's simplicity. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiOrthogonalDNaturalOmegaComparison
open Matrix CFSGOrthogonalDSerreMatrices TauCetiOrthogonalDNaturalRootCoordinates
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.RankThree.PartTwo.Census.Carrier.SpinD CFSG.Assembly.LowTwoRank

variable {K : Type} [Field K] {r : ℕ}

abbrev naturalImage (K : Type) [Field K] (r : ℕ) :=
  (elementaryRootGroup K r).map (toLinEquiv (Index r) K).toMonoidHom

theorem root_mem_image (neg : Bool) (i : Fin r) (a : K) :
    toLinEquiv (Index r) K (rootTransvection K r neg i a) ∈ naturalImage K r :=
  ⟨rootTransvection K r neg i a,rootTransvection_mem K r neg i a,rfl⟩

theorem simple_mem_image (hr : 4 ≤ r) :
    SimpleMem (plusFrame r K (by omega)) (naturalImage K r) (by omega) := by
  refine ⟨fun k hk => ⟨fun a => ?_,fun a => ?_⟩,fun a => ?_,fun a => ?_⟩
  · have hh := root_mem_image (K := K) false k a
    rw [root_to_eichler] at hh
    simpa only [rootX,rootY,dif_pos hk,Bool.false_eq_true,if_false,
      plusFrame_vec,plusVec_true,plusVec_false] using hh
  · have hh := root_mem_image (K := K) true k a
    rw [root_to_eichler] at hh
    simpa only [rootX,rootY,dif_pos hk,if_true,
      plusFrame_vec,plusVec_true,plusVec_false] using hh
  · let k : Fin r := ⟨r-1,by omega⟩
    have hk : ¬k.val+1<r := by dsimp only [k]; omega
    have hp : previous r k=⟨r-2,by omega⟩ := by
      apply Fin.ext
      dsimp only [previous,k]
      omega
    have hh := root_mem_image (K := K) false k a
    rw [root_to_eichler] at hh
    simpa only [rootX,rootY,dif_neg hk,Bool.false_eq_true,if_false,hp,k,
      plusFrame_vec,plusVec_true,plusVec_false] using hh
  · let k : Fin r := ⟨r-1,by omega⟩
    have hk : ¬k.val+1<r := by dsimp only [k]; omega
    have hp : previous r k=⟨r-2,by omega⟩ := by
      apply Fin.ext
      dsimp only [previous,k]
      omega
    have hh := root_mem_image (K := K) true k a
    rw [root_to_eichler] at hh
    simpa only [rootX,rootY,dif_neg hk,if_true,hp,k,
      plusFrame_vec,plusVec_true,plusVec_false] using hh

theorem natural_image_eq_native_elementary (hr : 4 ≤ r) :
    naturalImage K r=elementaryGroup (quadPlus r K) :=
  le_antisymm natural_le_native_elementary
    (elementaryGroup_le_of_simple (by omega) (simple_mem_image hr))

theorem native_omega_eq_natural (hr : 4 ≤ r) :
    StatedOmega (StatedQuadPlus r K)=elementaryRootGroup K r := by
  rw [statedOmega_quadPlus_eq_map (by omega),←natural_image_eq_native_elementary hr]
  ext g
  constructor
  · rintro ⟨v,⟨u,hu,rfl⟩,he⟩
    have hh : u=g := ((toLinEquiv (Index r) K).symm_apply_apply u).symm.trans he
    exact hh ▸ hu
  · intro hg
    exact ⟨toLinEquiv (Index r) K g,⟨g,hg,rfl⟩,
      (toLinEquiv (Index r) K).symm_apply_apply g⟩

def naturalEquivOmega (hr : 4 ≤ r) :
    elementaryRootGroup K r ≃* StatedOmega (StatedQuadPlus r K) :=
  MulEquiv.subgroupCongr (native_omega_eq_natural hr).symm

def projectiveEquivStated (hr : 4 ≤ r) :
    elementaryProjective K r ≃* StatedProj (StatedOmega (StatedQuadPlus r K)) :=
  (CFSGCenterQuotientEquiv.equiv (naturalEquivOmega hr)).trans
    (QuotientGroup.quotientMulEquivOfEq (center_statedOmega_quadPlus (by omega)))

end SymmetricSubgroupAsymptotics.TauCetiOrthogonalDNaturalOmegaComparison
