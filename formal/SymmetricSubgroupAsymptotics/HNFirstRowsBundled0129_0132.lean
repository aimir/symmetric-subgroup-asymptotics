import SymmetricSubgroupAsymptotics.ModeOneSeedStream
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.HN
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.HNFirstRow0129
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "04122333102400241003144400104101020401130002300114422000303104044313032400302044\n03412142313002221104100210404100020300304001000001000"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 133 => nativeEntry CFSG.Models.MatrixGroups.HN.rows1 129 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.HNFirstRow0129
namespace SymmetricSubgroupAsymptotics.HNFirstRow0130
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "01402030240331233213212414044411430014114312204331141242331212020442041213024133\n01301043434403023140204420230100010200304000000100120"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 133 => nativeEntry CFSG.Models.MatrixGroups.HN.rows1 130 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.HNFirstRow0130
namespace SymmetricSubgroupAsymptotics.HNFirstRow0131
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "00000000000000000000000000000000000000000000000000000000000000000000000000000000\n00000000000000000000000000010000000000000000000000000"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 133 => nativeEntry CFSG.Models.MatrixGroups.HN.rows1 131 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.HNFirstRow0131
namespace SymmetricSubgroupAsymptotics.HNFirstRow0132
open ModeOneSeedStream ActualNativeModeOneMatrixEquivalence
def literal : String := "02312431334202434031211042100400140404030330104331024223041312024304010332014422\n03112031023202010213300240030200020300403002000000021"
set_option maxRecDepth 8192 in
theorem row_eq : entries literal.toList =
    List.ofFn (fun j : Fin 133 => nativeEntry CFSG.Models.MatrixGroups.HN.rows1 132 j.val) := by
  decide +kernel
end SymmetricSubgroupAsymptotics.HNFirstRow0132
