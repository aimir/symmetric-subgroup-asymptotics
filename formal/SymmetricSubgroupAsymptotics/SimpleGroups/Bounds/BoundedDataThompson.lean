import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.ExtraspecialNormalFormFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.SporadicSectionFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativeThompsonNumerical
import CFSG.Sporadic.ThSchreier.Perfect
import CFSG.Sporadic.Th.Max3.Core

/-! Thompson's group contains a perfect group `2 ^ (1 + 8) . A₉`. No vector of the module `2 ^ 8` is orthogonal to all
its images, so every abelian normal subgroup inside the extraspecial group is central and proper subgroups of the simple
group have index at least 160. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataThompson
open PrimitiveSocleRawStructure PrimitiveNonaffineBudget StrongClassBoundPrimitiveReduction SimpleIndexFloor
open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Certificates

abbrev Mat := Matrix (Fin 8) (Fin 8) (ZMod 2)

def e2 : Mat := ![![0, 1, 1, 0, 1, 0, 0, 1],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 1, 1, 0, 1, 1],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 1, 1, 1, 1, 1],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0]]

def e3 : Mat := ![![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 1],
    ![0, 1, 1, 0, 1, 0, 0, 1],
    ![1, 1, 0, 0, 0, 0, 0, 1],
    ![0, 1, 1, 1, 1, 0, 1, 1],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 1, 0, 1, 0],
    ![1, 1, 1, 0, 0, 1, 0, 1]]

def e4 : Mat := ![![0, 1, 1, 0, 0, 0, 0, 1],
    ![1, 1, 1, 0, 1, 1, 0, 1],
    ![1, 0, 0, 1, 0, 1, 1, 0],
    ![1, 1, 0, 0, 0, 1, 0, 0],
    ![0, 1, 1, 1, 1, 1, 0, 1],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 1, 0, 0, 0],
    ![0, 0, 1, 0, 1, 1, 0, 1]]

def e5 : Mat := ![![0, 1, 0, 1, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0],
    ![1, 1, 0, 1, 1, 1, 0, 1],
    ![1, 1, 0, 0, 1, 1, 0, 0],
    ![1, 0, 1, 0, 1, 1, 1, 1],
    ![1, 1, 1, 0, 1, 1, 0, 1],
    ![0, 0, 1, 0, 1, 1, 1, 1],
    ![1, 0, 0, 0, 0, 1, 1, 0]]

def X : Mat := Matrix.of xv
def Y : Mat := Matrix.of yv

theorem e2_eq : X * Y = e2 := by decide +kernel
theorem e3_eq : Y * e2 = e3 := by decide +kernel
theorem e4_eq : e3 * e3 = e4 := by decide +kernel
theorem e5_eq : e4 * e4 = e5 := by decide +kernel

def f : Fin 6 → Mat := ![X, Y, e2, e3, e4, e5]

/-- Every nonzero vector is non-orthogonal to one of six of its images. -/
theorem moved : ∀ v : Fin 8 → ZMod 2, v ≠ 0 → ∃ j, ExtraspecialNF.bil c v (Matrix.vecMul v (f j)) ≠ 0 := by
  decide +kernel

theorem acts_x : ExtraspecialNormalFormFloor.Acts z q x X :=
  @ExtraspecialNormalFormFloor.acts_of J inferInstance 8 z q c symplectic_rel x z_mul_x xv (conj_nf_zero x xz xv x_conj_q)

theorem acts_y : ExtraspecialNormalFormFloor.Acts z q y Y :=
  @ExtraspecialNormalFormFloor.acts_of J inferInstance 8 z q c symplectic_rel y z_mul_y yv (conj_nf_zero y yz yv y_conj_q)

/-- Elements of `M` that act by the six matrices. -/
theorem exists_acts (j : Fin 6) : ∃ g ∈ Max3.M, ExtraspecialNormalFormFloor.Acts z q g (f j) := by
  have h2 := acts_x.mul acts_y e2_eq
  have h3 := acts_y.mul h2 e3_eq
  have h4 := h3.mul h3 e4_eq
  have h5 := h4.mul h4 e5_eq
  have m2 := Max3.M.mul_mem y_mem_M x_mem_M
  have m3 := Max3.M.mul_mem m2 y_mem_M
  have m4 := Max3.M.mul_mem m3 m3
  fin_cases j
  exacts [⟨_, x_mem_M, acts_x⟩, ⟨_, y_mem_M, acts_y⟩, ⟨_, m2, h2⟩, ⟨_, m3, h3⟩, ⟨_, m4, h4⟩,
    ⟨_, Max3.M.mul_mem m4 m4, h5⟩]

theorem floor {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (e : J ≃* G) : Floor G 160 :=
  @ExtraspecialNormalFormFloor.floor J inferInstance 8 z q c Max3.Q Max3.M G inferInstance inferInstance inferInstance e
    symplectic_rel z_ne_one (fun i j => c_symm j i) (by decide) rfl (Fin 6) f moved exists_acts Q_le_M
    CFSG.Sporadic.ThSchreier.isPerfect_M normal_Q_subgroupOf_M isExtraspecialPGroup_Q 4 160 card_Q (by decide)
    (by decide)

theorem budget : Budget 160 ((90745943887872000 / 160 + 1) * 1) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

theorem of_equiv {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hn : ¬IsMulCommutative G) (e : J ≃* G) :
    BoundedData G :=
  SporadicSectionFloor.boundedData hn 90745943887872000 1 160 ((Nat.card_congr e.symm.toEquiv).trans natCard_J)
    (by
      rw [@CFSGReduction.outer_card_congr G J inferInstance inferInstance e.symm]
      exact NativeThompsonNumerical.outer_seed_card_eq_one.le)
    (floor e) (by decide) budget (by decide)

end SymmetricSubgroupAsymptotics.BoundedDataThompson
