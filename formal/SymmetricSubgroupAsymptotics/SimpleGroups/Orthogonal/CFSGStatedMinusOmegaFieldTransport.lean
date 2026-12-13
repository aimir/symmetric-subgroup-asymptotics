import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCenterQuotientEquiv

/-! Genuine coefficient transport for the exact stated nonsplit quadratic
Omega groups. Both directions map matrices entrywise. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CFSGStatedMinusOmegaFieldTransport
open CFSG.RankThree.PartTwo.Census.Carrier.SpinD
open CFSG.Assembly.LowTwoRank CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
variable {F K : Type} [Field F] [Field K]

def glEquiv (e : F ≃+* K) (I : Type) [Fintype I] [DecidableEq I] : GL I F ≃* GL I K where
  toFun := Matrix.GeneralLinearGroup.map e.toRingHom
  invFun := Matrix.GeneralLinearGroup.map e.symm.toRingHom
  left_inv g := by
    apply Units.ext
    ext i j
    exact e.symm_apply_apply ((g : Matrix I I F) i j)
  right_inv g := by
    apply Units.ext
    ext i j
    exact e.apply_symm_apply ((g : Matrix I I K) i j)
  map_mul' := map_mul _

private theorem mapped_isometry (e : F ≃+* K) (n : ℕ) (b c : F)
    (A : GL (Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2) F)
    (hA : ∀ v, StatedQuadMinus n F b c ((A : Matrix _ _ F) *ᵥ v) = StatedQuadMinus n F b c v) :
    ∀ v, StatedQuadMinus n K (e b) (e c)
      ((glEquiv e _ A : Matrix _ _ K) *ᵥ v) = StatedQuadMinus n K (e b) (e c) v := by
  intro v
  let w := e.symm ∘ v
  have hv : e ∘ w = v := by funext i; exact e.apply_symm_apply (v i)
  have h : e.toRingHom (StatedQuadMinus n F b c ((A : Matrix _ _ F) *ᵥ w)) =
      e.toRingHom (StatedQuadMinus n F b c w) := congrArg e (hA w)
  rw [← statedQuadMinus_map e.toRingHom n b c _,
    ← statedQuadMinus_map e.toRingHom n b c _] at h
  change StatedQuadMinus n K (e b) (e c) (e ∘ ((A : Matrix _ _ F) *ᵥ w)) =
    StatedQuadMinus n K (e b) (e c) (e ∘ w) at h
  have hm : e ∘ ((A : Matrix _ _ F) *ᵥ w) =
      (((glEquiv e _ A : GL (Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2) K) :
        Matrix (Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2)
          (Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2) K) *ᵥ v) := by
    funext i
    have hmap := e.toRingHom.map_mulVec (A : Matrix _ _ F) w i
    change e (((A : Matrix _ _ F) *ᵥ w) i) =
      (((A : Matrix _ _ F).map e.toRingHom) *ᵥ (e ∘ w)) i at hmap
    rw [hv] at hmap
    exact hmap
  rwa [hm,hv] at h

private theorem map_isometries_le (e : F ≃+* K) (n : ℕ) (b c : F) :
    (Subgroup.closure {A : GL (Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2) F | ∀ v,
      StatedQuadMinus n F b c ((A : Matrix _ _ F) *ᵥ v) = StatedQuadMinus n F b c v}).map
      (glEquiv e _).toMonoidHom ≤
    Subgroup.closure {A : GL (Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2) K | ∀ v,
      StatedQuadMinus n K (e b) (e c) ((A : Matrix _ _ K) *ᵥ v) =
        StatedQuadMinus n K (e b) (e c) v} := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  intro A hA
  exact Subgroup.subset_closure (mapped_isometry e n b c A hA)

theorem map_omega_le (e : F ≃+* K) (n : ℕ) (b c : F) :
    (StatedOmega (StatedQuadMinus n F b c)).map (glEquiv e _).toMonoidHom ≤
      StatedOmega (StatedQuadMinus n K (e b) (e c)) := by
  rw [StatedOmega, Subgroup.map_commutator]
  exact Subgroup.commutator_mono (map_isometries_le e n b c) (map_isometries_le e n b c)

theorem map_omega_eq (e : F ≃+* K) (n : ℕ) (b c : F) :
    (StatedOmega (StatedQuadMinus n F b c)).map (glEquiv e _).toMonoidHom =
      StatedOmega (StatedQuadMinus n K (e b) (e c)) := by
  apply le_antisymm (map_omega_le e n b c)
  intro g hg
  have hi : glEquiv e.symm _ g ∈ StatedOmega (StatedQuadMinus n F b c) := by
    have h := (map_omega_le e.symm n (e b) (e c))
      (show glEquiv e.symm _ g ∈ (StatedOmega (StatedQuadMinus n K (e b) (e c))).map
        (glEquiv e.symm _).toMonoidHom from ⟨g,hg,rfl⟩)
    simpa only [e.symm_apply_apply] using h
  refine ⟨glEquiv e.symm _ g,hi,?_⟩
  exact (glEquiv e _).apply_symm_apply g

def omegaEquiv (e : F ≃+* K) (n : ℕ) (b c : F) :
    StatedOmega (StatedQuadMinus n F b c) ≃*
      StatedOmega (StatedQuadMinus n K (e b) (e c)) :=
  ((glEquiv e _).subgroupMap _).trans (MulEquiv.subgroupCongr (map_omega_eq e n b c))

theorem irreducible_map (e : F ≃+* K) (b c : F)
    (hirr : ∀ x : F, x^2+b*x+c ≠ 0) : ∀ x : K, x^2+e b*x+e c ≠ 0 := by
  intro x hx
  apply hirr (e.symm x)
  apply e.injective
  simpa only [map_add,map_mul,map_pow,map_zero,e.apply_symm_apply] using hx

/-- Full-centre quotient transport; the actual stated scalar denominator is
identified by the upstream proved centre theorem on BOTH sides. -/
def projectiveOmegaEquiv [Finite F] [Finite K] (e : F ≃+* K) (n : ℕ) (hn : 4 ≤ n) (b c : F)
    (hirr : ∀ x : F, x^2+b*x+c ≠ 0) :
    StatedProj (StatedOmega (StatedQuadMinus n F b c)) ≃*
      StatedProj (StatedOmega (StatedQuadMinus n K (e b) (e c))) :=
  (QuotientGroup.quotientMulEquivOfEq (center_statedOmega_quadMinus hn hirr).symm).trans
    ((CFSGCenterQuotientEquiv.equiv (omegaEquiv e n b c)).trans
      (QuotientGroup.quotientMulEquivOfEq (center_statedOmega_quadMinus hn (irreducible_map e b c hirr))))

end SymmetricSubgroupAsymptotics.CFSGStatedMinusOmegaFieldTransport
