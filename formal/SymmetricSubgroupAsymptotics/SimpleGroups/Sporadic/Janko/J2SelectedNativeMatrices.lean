import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Janko.CFSGJankoTwoSelectedBaseCaches
import CFSG.Sporadic.J2.Setup

/-! Selected exact two-matrix pilot. No old/native identification is assumed. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.J2SelectedNativeMatrices

theorem first_matrix : CFSG.Sporadic.J2.mat CFSG.Sporadic.J2.a =
    CFSGJankoTwoSelectedBaseCaches.matrixA := by
  rw [CFSG.Sporadic.J2.mat_a]
  decide +kernel

theorem second_matrix : CFSG.Sporadic.J2.mat CFSG.Sporadic.J2.b =
    CFSGJankoTwoSelectedBaseCaches.matrixB := by
  rw [CFSG.Sporadic.J2.mat_b]
  decide +kernel

end SymmetricSubgroupAsymptotics.J2SelectedNativeMatrices
