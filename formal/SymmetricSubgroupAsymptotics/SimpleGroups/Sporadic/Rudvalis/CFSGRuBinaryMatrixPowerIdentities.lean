import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Rudvalis.CFSGRuFirstSquareRow
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Rudvalis.CFSGRuSelectedSecondFourthRowPilot
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Rudvalis.CFSGRuSecondFourthRow

/-! The two FULL identities for the SAME original binary28 matrices.
All arithmetic resides in separately checked selected-row modules.
This source assembles their exact rows by matrix extensionality only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
namespace SymmetricSubgroupAsymptotics.CFSGRuBinaryMatrixPowerIdentities
open CFSG.Models.MatrixGroups.Ru

theorem first_square : CFSG.Models.MatrixData.matrix 2 28 rows1 ^ 2 = 1 := by
  ext i z
  fin_cases i
  · exact CFSGRuFirstSquareRow0.row_identity z
  · exact CFSGRuFirstSquareRow1.row_identity z
  · exact CFSGRuFirstSquareRow2.row_identity z
  · exact CFSGRuFirstSquareRow3.row_identity z
  · exact CFSGRuFirstSquareRow4.row_identity z
  · exact CFSGRuFirstSquareRow5.row_identity z
  · exact CFSGRuFirstSquareRow6.row_identity z
  · exact CFSGRuFirstSquareRow7.row_identity z
  · exact CFSGRuFirstSquareRow8.row_identity z
  · exact CFSGRuFirstSquareRow9.row_identity z
  · exact CFSGRuFirstSquareRow10.row_identity z
  · exact CFSGRuFirstSquareRow11.row_identity z
  · exact CFSGRuFirstSquareRow12.row_identity z
  · exact CFSGRuFirstSquareRow13.row_identity z
  · exact CFSGRuFirstSquareRow14.row_identity z
  · exact CFSGRuFirstSquareRow15.row_identity z
  · exact CFSGRuFirstSquareRow16.row_identity z
  · exact CFSGRuFirstSquareRow17.row_identity z
  · exact CFSGRuFirstSquareRow18.row_identity z
  · exact CFSGRuFirstSquareRow19.row_identity z
  · exact CFSGRuFirstSquareRow20.row_identity z
  · exact CFSGRuFirstSquareRow21.row_identity z
  · exact CFSGRuFirstSquareRow22.row_identity z
  · exact CFSGRuFirstSquareRow23.row_identity z
  · exact CFSGRuFirstSquareRow24.row_identity z
  · exact CFSGRuFirstSquareRow25.row_identity z
  · exact CFSGRuFirstSquareRow26.row_identity z
  · exact CFSGRuFirstSquareRow27.row_identity z

theorem second_fourth : CFSG.Models.MatrixData.matrix 2 28 rows2 ^ 4 = 1 := by
  ext i z
  fin_cases i
  · exact CFSGRuSelectedSecondFourthRowPilot.selected_fourth_power_row_identity z
  · exact CFSGRuSecondFourthRow1.row_identity z
  · exact CFSGRuSecondFourthRow2.row_identity z
  · exact CFSGRuSecondFourthRow3.row_identity z
  · exact CFSGRuSecondFourthRow4.row_identity z
  · exact CFSGRuSecondFourthRow5.row_identity z
  · exact CFSGRuSecondFourthRow6.row_identity z
  · exact CFSGRuSecondFourthRow7.row_identity z
  · exact CFSGRuSecondFourthRow8.row_identity z
  · exact CFSGRuSecondFourthRow9.row_identity z
  · exact CFSGRuSecondFourthRow10.row_identity z
  · exact CFSGRuSecondFourthRow11.row_identity z
  · exact CFSGRuSecondFourthRow12.row_identity z
  · exact CFSGRuSecondFourthRow13.row_identity z
  · exact CFSGRuSecondFourthRow14.row_identity z
  · exact CFSGRuSecondFourthRow15.row_identity z
  · exact CFSGRuSecondFourthRow16.row_identity z
  · exact CFSGRuSecondFourthRow17.row_identity z
  · exact CFSGRuSecondFourthRow18.row_identity z
  · exact CFSGRuSecondFourthRow19.row_identity z
  · exact CFSGRuSecondFourthRow20.row_identity z
  · exact CFSGRuSecondFourthRow21.row_identity z
  · exact CFSGRuSecondFourthRow22.row_identity z
  · exact CFSGRuSecondFourthRow23.row_identity z
  · exact CFSGRuSecondFourthRow24.row_identity z
  · exact CFSGRuSecondFourthRow25.row_identity z
  · exact CFSGRuSecondFourthRow26.row_identity z
  · exact CFSGRuSecondFourthRow27.row_identity z

end SymmetricSubgroupAsymptotics.CFSGRuBinaryMatrixPowerIdentities
