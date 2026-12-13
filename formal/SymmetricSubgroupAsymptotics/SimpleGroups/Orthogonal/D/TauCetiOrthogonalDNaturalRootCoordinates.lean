import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDElementaryGroup
import CFSG.RankThree.PartTwo.Census.Carrier.SpinDGen
import CFSG.ClassicalGroups.Orthogonal.Matrix
import CFSG.ClassicalGroups.Orthogonal.Models

/-! The old NATURAL D matrices, rather than the old integral Serre model,
have the exact native Eichler root coordinates. All identities are valid in
characteristic two. This is a literal coefficient/action comparison and has
no simplicity or recognition premise. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiOrthogonalDNaturalRootCoordinates
open Matrix QuadraticMap CFSGOrthogonalDSerreMatrices
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin

variable {K : Type} [Field K] {r : ℕ}

theorem polar_basis (j : Index r) (v : Index r → K) :
    polar (quadPlus r K) v (Pi.single j 1) = v j.swap := by
  rw [polar_comm]
  cases j with
  | inl j => exact polar_single_inl_quadPlus j v
  | inr j => exact polar_single_inr_quadPlus j v

theorem sparse_eq_eichler (x y : Index r) (hxy : x ≠ y.swap) (a : K)
    (A : (Mat K r)ˣ)
    (hA : (A : Mat K r)=1+a •
      (Matrix.single x y.swap 1-Matrix.single y x.swap 1)) :
    toLinEquiv (Index r) K A =
      eichler (quadPlus r K) (Pi.single y 1) (a • Pi.single x 1) := by
  have hpol : polar (quadPlus r K) (Pi.single y 1) (a • Pi.single x 1)=0 := by
    rw [polar_smul_right,polar_basis]
    have hxswap : x.swap ≠ y := by
      intro he
      apply hxy
      simpa only [Sum.swap_swap] using congrArg Sum.swap he
    simp only [Pi.single_apply,if_neg hxswap,smul_zero]
  apply LinearEquiv.ext
  intro v
  rw [toLinEquiv_apply,hA,eichler_apply (quadPlus_single y) hpol,
    polar_smul_right,polar_basis,polar_basis,QuadraticMap.map_smul,quadPlus_single]
  simp only [smul_eq_mul,mul_zero,zero_mul,add_zero,Matrix.add_mulVec,
    Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.single_mulVec_eq]
  funext j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  split_ifs <;> ring

def rootX (r : ℕ) (neg : Bool) (i : Fin r) : Index r :=
  if h : i.val+1<r then
    if neg then .inl ⟨i.val+1,h⟩ else .inl i
  else if neg then .inr i else .inl (previous r i)

def rootY (r : ℕ) (neg : Bool) (i : Fin r) : Index r :=
  if h : i.val+1<r then
    if neg then .inr i else .inr ⟨i.val+1,h⟩
  else if neg then .inr (previous r i) else .inl i

theorem root_pair_distinct (neg : Bool) (i : Fin r) :
    rootX r neg i ≠ (rootY r neg i).swap := by
  cases neg with
  | false =>
    by_cases hi : i.val+1<r
    · have hne : (Sum.inl i : Index r) ≠ Sum.inl ⟨i.val+1,hi⟩ := by
        intro he
        have hh := congrArg Fin.val (Sum.inl.inj he)
        change i.val=i.val+1 at hh
        omega
      simpa only [rootX,rootY,dif_pos hi,Bool.false_eq_true,if_false,Sum.swap_inr] using hne
    · simpa only [rootX,rootY,dif_neg hi,Bool.false_eq_true,if_false,Sum.swap_inl] using
        (show (Sum.inl (previous r i) : Index r) ≠ Sum.inr i from by intro he; cases he)
  | true =>
    by_cases hi : i.val+1<r
    · have hne : (Sum.inl ⟨i.val+1,hi⟩ : Index r) ≠ Sum.inl i := by
        intro he
        have hh := congrArg Fin.val (Sum.inl.inj he)
        change i.val+1=i.val at hh
        omega
      simpa only [rootX,rootY,dif_pos hi,if_true,Sum.swap_inr] using hne
    · simpa only [rootX,rootY,dif_neg hi,if_true,Sum.swap_inr] using
        (show (Sum.inr i : Index r) ≠ Sum.inl (previous r i) from by intro he; cases he)

theorem root_matrix_sparse (neg : Bool) (i : Fin r) (a : K) :
    (rootTransvection K r neg i a : Mat K r) =
      1+a • (Matrix.single (rootX r neg i) (rootY r neg i).swap 1-
        Matrix.single (rootY r neg i) (rootX r neg i).swap 1) := by
  cases neg <;> by_cases hi : i.val+1<r
  all_goals
    simp only [rootTransvection_val,rootMatrix,positive,negative,rootX,rootY,hi,
      dif_pos,dif_neg,dite_false,dite_true,Bool.false_eq_true,if_false,if_true,Sum.swap_inl,Sum.swap_inr,
      Matrix.transpose_sub,Matrix.transpose_single]

theorem root_to_eichler (neg : Bool) (i : Fin r) (a : K) :
    toLinEquiv (Index r) K (rootTransvection K r neg i a) =
      eichler (quadPlus r K) (Pi.single (rootY r neg i) 1)
        (a • Pi.single (rootX r neg i) 1) :=
  sparse_eq_eichler _ _ (root_pair_distinct neg i) a _ (root_matrix_sparse neg i a)

theorem natural_le_native_elementary :
    (elementaryRootGroup K r).map (toLinEquiv (Index r) K).toMonoidHom ≤
      elementaryGroup (quadPlus r K) := by
  rw [Subgroup.map_le_iff_le_comap]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨neg,i,a,rfl⟩
  change toLinEquiv (Index r) K (rootTransvection K r neg i a) ∈
    elementaryGroup (quadPlus r K)
  rw [root_to_eichler]
  exact eichler_mem_elementaryGroup _ _ _

end SymmetricSubgroupAsymptotics.TauCetiOrthogonalDNaturalRootCoordinates
