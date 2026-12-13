import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.UpstreamCoThreeMatrixSeeds
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ActualNativeModeOneMatrixEquivalence
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Co3

/-! The exact old Co3 matrix model and the actual pinned native Co3 model.
The generic finite-monoid theorem supplies the unit/subgroup comparison;
both actual seed matrix equalities are checked here from source literals.
No order, simplicity, generator recovery or recognition premise occurs. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoThreeActualNativeMatrixEquivalence
open CFSG.Blueprint.NativeSporadic UpstreamCoThreeMatrixSeeds

private theorem first_entries_check :
    (ActualNativeModeOneMatrixEquivalence.modeOneEntries firstSeed ==
      ActualNativeModeOneMatrixEquivalence.expectedEntries 22
        CFSG.Models.MatrixGroups.Co3.rows1) = true := by decide +kernel

private theorem second_entries_check :
    (ActualNativeModeOneMatrixEquivalence.modeOneEntries secondSeed ==
      ActualNativeModeOneMatrixEquivalence.expectedEntries 22
        CFSG.Models.MatrixGroups.Co3.rows2) = true := by decide +kernel

theorem first_seed_matrix : decode 2 22 1 firstSeed =
    CFSG.Models.MatrixData.matrix 2 22 CFSG.Models.MatrixGroups.Co3.rows1 :=
  ActualNativeModeOneMatrixEquivalence.matrix_eq_of_entries 2 22 firstSeed
    CFSG.Models.MatrixGroups.Co3.rows1 (by simpa only [beq_iff_eq] using first_entries_check)

theorem second_seed_matrix : decode 2 22 1 secondSeed =
    CFSG.Models.MatrixData.matrix 2 22 CFSG.Models.MatrixGroups.Co3.rows2 :=
  ActualNativeModeOneMatrixEquivalence.matrix_eq_of_entries 2 22 secondSeed
    CFSG.Models.MatrixGroups.Co3.rows2 (by simpa only [beq_iff_eq] using second_entries_check)

def nativeToOld : Co3 ≃* CFSG.Models.MatrixGroups.Co3.Model :=
  toLiteral.trans
    (MatrixSeedMonoidUnitsEquivalence.equiv_of_decoded_eq 2 22
      CFSG.Models.MatrixGroups.Co3.rows1 CFSG.Models.MatrixGroups.Co3.rows2
      (decode 2 22 1 firstSeed) (decode 2 22 1 secondSeed)
      first_seed_matrix second_seed_matrix)

attribute [local irreducible] firstSeed secondSeed decode
  CFSG.Models.MatrixData.matrix CFSG.Models.MatrixGroups.Co3.rows1
  CFSG.Models.MatrixGroups.Co3.rows2

theorem nativeToOld_value (x : Co3) :
    (((nativeToOld x : CFSG.Models.MatrixGroups.Co3.Model) :
      Matrix.GeneralLinearGroup (Fin 22) (ZMod 2)) : Matrix (Fin 22) (Fin 22) (ZMod 2)) =
      ((toLiteral x : seedMonoid 2 22 1 firstSeed secondSeed) :
        Matrix (Fin 22) (Fin 22) (ZMod 2)) :=
  MatrixSeedMonoidUnitsEquivalence.equiv_of_decoded_eq_value 2 22
    CFSG.Models.MatrixGroups.Co3.rows1 CFSG.Models.MatrixGroups.Co3.rows2
    (decode 2 22 1 firstSeed) (decode 2 22 1 secondSeed)
    first_seed_matrix second_seed_matrix (toLiteral x)

end SymmetricSubgroupAsymptotics.CoThreeActualNativeMatrixEquivalence
