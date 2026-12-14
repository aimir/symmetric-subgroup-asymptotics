import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CyclicVectorCommutant
import SymmetricSubgroupAsymptotics.SimpleGroups.CyclicSylowNormalizerSolvable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Certificate consumer for an ACTUAL matrix subgroup. A literal right
inverse is sufficient; no characteristic-polynomial recognition premise.
The concrete Co2 certificate remains a separate, unexecuted producer gate. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CyclicMatrixNormalizerSolvable
theorem of_right_inverse {K : Type*} [Field K] {n : ℕ}
    (H : Subgroup (GL (Fin n) K)) (r : H) (v : Fin n → K)
    (L : Matrix (Fin n) (Fin n) K)
    (hL : CyclicVectorCommutant.krylovMatrix
      (Matrix.toLin' (((r : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)) v * L = 1) :
    Group.IsSolvable (Subgroup.normalizer (Subgroup.zpowers r : Set H)) := by
  let Q : Subgroup H := Subgroup.zpowers r
  let C : Subgroup H := Subgroup.centralizer (Q : Set H)
  letI : IsCyclic Q := Subgroup.isCyclic_zpowers r
  letI : IsMulCommutative C := isMulCommutative_iff.mpr (by
    intro x y
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    apply CyclicVectorCommutant.matrix_commute_of_right_inverse
      (((r : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K) v L hL
    · have hc := (Subgroup.mem_centralizer_iff.1 x.2) r (Subgroup.mem_zpowers r)
      exact congrArg (fun z : H => ((z : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) hc.symm
    · have hc := (Subgroup.mem_centralizer_iff.1 y.2) r (Subgroup.mem_zpowers r)
      exact congrArg (fun z : H => ((z : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) hc.symm)
  exact CyclicSylowNormalizerSolvable.of_centralizer Q (inferInstance : Group.IsSolvable C)
end SymmetricSubgroupAsymptotics.CyclicMatrixNormalizerSolvable
