import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoActualWordBinding
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoSelectedKrylov
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CyclicMatrixNormalizerSolvable

set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoTwoKrylovActualCertificate
open CFSG.Sporadic.SmallF2 CoTwoActualWordBinding
open CoTwoSelectedKrylov

theorem matrix_r_eq :
    ((((r : Model) : GL (Fin D.d) (ZMod 2)) : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) : M) = m8 := by
  have hA : mA D = m0 := seedA_eq.symm
  have hB : mB D = m1 := seedB_eq.symm
  have h2 : m1 ^ 2 = m2 := by simpa only [pow_two] using stage2
  have h3 : m1 ^ 3 = m3 := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, h2]; exact stage3
  rw [matrix_r, hA, hB, h3, h2, stage4, stage5, stage6, stage7, stage8]

theorem inverse_certificate : CyclicVectorCommutant.krylovMatrix
    (Matrix.toLin' (((((r : Model) : GL (Fin D.d) (ZMod 2)) : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) : M))) CoTwoSelectedKrylov.v * CoTwoSelectedKrylov.L = 1 := by
  rw [matrix_r_eq]
  exact krylov_right_inverse

theorem normalizer_soluble :
    Group.IsSolvable (Subgroup.normalizer (Subgroup.zpowers r : Set Model)) :=
  CyclicMatrixNormalizerSolvable.of_right_inverse (J D) r CoTwoSelectedKrylov.v CoTwoSelectedKrylov.L inverse_certificate
end SymmetricSubgroupAsymptotics.CoTwoKrylovActualCertificate
