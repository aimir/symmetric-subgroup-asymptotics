import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSuzPackedBrayCacheB2
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSuzFirstSquareKroneckerCaches
section

/-! ONE edge of the fixed positive Suz DAG;64 selected row checks. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductB2
open MatrixKroneckerProductReflection

private theorem check_row_00 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 0*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 0 j%3 := by
  decide +kernel

private theorem check_row_01 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 1*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 1 j%3 := by
  decide +kernel

private theorem check_row_02 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 2*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 2 j%3 := by
  decide +kernel

private theorem check_row_03 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 3*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 3 j%3 := by
  decide +kernel

private theorem check_row_04 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 4*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 4 j%3 := by
  decide +kernel

private theorem check_row_05 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 5*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 5 j%3 := by
  decide +kernel

private theorem check_row_06 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 6*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 6 j%3 := by
  decide +kernel

private theorem check_row_07 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 7*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 7 j%3 := by
  decide +kernel

private theorem check_row_08 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 8*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 8 j%3 := by
  decide +kernel

private theorem check_row_09 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 9*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 9 j%3 := by
  decide +kernel

private theorem check_row_10 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 10*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 10 j%3 := by
  decide +kernel

private theorem check_row_11 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 11*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 11 j%3 := by
  decide +kernel

private theorem check_row_12 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 12*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 12 j%3 := by
  decide +kernel

private theorem check_row_13 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 13*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 13 j%3 := by
  decide +kernel

private theorem check_row_14 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 14*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 14 j%3 := by
  decide +kernel

private theorem check_row_15 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 15*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 15 j%3 := by
  decide +kernel

private theorem check_row_16 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 16*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 16 j%3 := by
  decide +kernel

private theorem check_row_17 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 17*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 17 j%3 := by
  decide +kernel

private theorem check_row_18 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 18*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 18 j%3 := by
  decide +kernel

private theorem check_row_19 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 19*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 19 j%3 := by
  decide +kernel

private theorem check_row_20 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 20*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 20 j%3 := by
  decide +kernel

private theorem check_row_21 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 21*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 21 j%3 := by
  decide +kernel

private theorem check_row_22 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 22*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 22 j%3 := by
  decide +kernel

private theorem check_row_23 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 23*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 23 j%3 := by
  decide +kernel

private theorem check_row_24 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 24*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 24 j%3 := by
  decide +kernel

private theorem check_row_25 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 25*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 25 j%3 := by
  decide +kernel

private theorem check_row_26 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 26*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 26 j%3 := by
  decide +kernel

private theorem check_row_27 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 27*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 27 j%3 := by
  decide +kernel

private theorem check_row_28 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 28*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 28 j%3 := by
  decide +kernel

private theorem check_row_29 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 29*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 29 j%3 := by
  decide +kernel

private theorem check_row_30 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 30*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 30 j%3 := by
  decide +kernel

private theorem check_row_31 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 31*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 31 j%3 := by
  decide +kernel

private theorem check_row_32 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 32*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 32 j%3 := by
  decide +kernel

private theorem check_row_33 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 33*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 33 j%3 := by
  decide +kernel

private theorem check_row_34 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 34*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 34 j%3 := by
  decide +kernel

private theorem check_row_35 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 35*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 35 j%3 := by
  decide +kernel

private theorem check_row_36 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 36*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 36 j%3 := by
  decide +kernel

private theorem check_row_37 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 37*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 37 j%3 := by
  decide +kernel

private theorem check_row_38 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 38*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 38 j%3 := by
  decide +kernel

private theorem check_row_39 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 39*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 39 j%3 := by
  decide +kernel

private theorem check_row_40 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 40*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 40 j%3 := by
  decide +kernel

private theorem check_row_41 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 41*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 41 j%3 := by
  decide +kernel

private theorem check_row_42 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 42*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 42 j%3 := by
  decide +kernel

private theorem check_row_43 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 43*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 43 j%3 := by
  decide +kernel

private theorem check_row_44 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 44*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 44 j%3 := by
  decide +kernel

private theorem check_row_45 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 45*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 45 j%3 := by
  decide +kernel

private theorem check_row_46 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 46*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 46 j%3 := by
  decide +kernel

private theorem check_row_47 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 47*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 47 j%3 := by
  decide +kernel

private theorem check_row_48 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 48*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 48 j%3 := by
  decide +kernel

private theorem check_row_49 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 49*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 49 j%3 := by
  decide +kernel

private theorem check_row_50 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 50*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 50 j%3 := by
  decide +kernel

private theorem check_row_51 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 51*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 51 j%3 := by
  decide +kernel

private theorem check_row_52 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 52*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 52 j%3 := by
  decide +kernel

private theorem check_row_53 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 53*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 53 j%3 := by
  decide +kernel

private theorem check_row_54 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 54*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 54 j%3 := by
  decide +kernel

private theorem check_row_55 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 55*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 55 j%3 := by
  decide +kernel

private theorem check_row_56 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 56*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 56 j%3 := by
  decide +kernel

private theorem check_row_57 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 57*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 57 j%3 := by
  decide +kernel

private theorem check_row_58 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 58*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 58 j%3 := by
  decide +kernel

private theorem check_row_59 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 59*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 59 j%3 := by
  decide +kernel

private theorem check_row_60 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 60*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 60 j%3 := by
  decide +kernel

private theorem check_row_61 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 61*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 61 j%3 := by
  decide +kernel

private theorem check_row_62 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 62*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 62 j%3 := by
  decide +kernel

private theorem check_row_63 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode 63*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit 63 j%3 := by
  decide +kernel

theorem packed_checks : ∀ i j : Fin 64,
    (((CFSGSuzPackedBrayCacheB.rowCode i*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheB2.digit i j%3 := by
  intro i j
  fin_cases i
  · exact check_row_00 j
  · exact check_row_01 j
  · exact check_row_02 j
  · exact check_row_03 j
  · exact check_row_04 j
  · exact check_row_05 j
  · exact check_row_06 j
  · exact check_row_07 j
  · exact check_row_08 j
  · exact check_row_09 j
  · exact check_row_10 j
  · exact check_row_11 j
  · exact check_row_12 j
  · exact check_row_13 j
  · exact check_row_14 j
  · exact check_row_15 j
  · exact check_row_16 j
  · exact check_row_17 j
  · exact check_row_18 j
  · exact check_row_19 j
  · exact check_row_20 j
  · exact check_row_21 j
  · exact check_row_22 j
  · exact check_row_23 j
  · exact check_row_24 j
  · exact check_row_25 j
  · exact check_row_26 j
  · exact check_row_27 j
  · exact check_row_28 j
  · exact check_row_29 j
  · exact check_row_30 j
  · exact check_row_31 j
  · exact check_row_32 j
  · exact check_row_33 j
  · exact check_row_34 j
  · exact check_row_35 j
  · exact check_row_36 j
  · exact check_row_37 j
  · exact check_row_38 j
  · exact check_row_39 j
  · exact check_row_40 j
  · exact check_row_41 j
  · exact check_row_42 j
  · exact check_row_43 j
  · exact check_row_44 j
  · exact check_row_45 j
  · exact check_row_46 j
  · exact check_row_47 j
  · exact check_row_48 j
  · exact check_row_49 j
  · exact check_row_50 j
  · exact check_row_51 j
  · exact check_row_52 j
  · exact check_row_53 j
  · exact check_row_54 j
  · exact check_row_55 j
  · exact check_row_56 j
  · exact check_row_57 j
  · exact check_row_58 j
  · exact check_row_59 j
  · exact check_row_60 j
  · exact check_row_61 j
  · exact check_row_62 j
  · exact check_row_63 j

def matrix : Matrix (Fin 64) (Fin 64) (ZMod 3) :=
  (CFSG.Models.MatrixData.matrix 3 64 CFSG.Models.MatrixGroups.Suz.rows2)*(CFSG.Models.MatrixData.matrix 3 64 CFSG.Models.MatrixGroups.Suz.rows2)

theorem cache : matrix=CFSGSuzPackedBrayCacheB2.data.matrix 3 := by
  exact product_eq_of_data (by decide : 0<64) _ _
    CFSGSuzPackedBrayCacheB.data CFSGSuzPackedBrayCacheB.data CFSGSuzPackedBrayCacheB2.data
    CFSGSuzPackedBrayCacheB.literal_source_binding CFSGSuzPackedBrayCacheB.literal_source_binding
    (by decide : 64*(3-1)^2<512) packed_checks

end SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductB2

end

end

section

/-! ONE edge of the fixed positive Suz DAG;64 selected row checks. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
open scoped Matrix BigOperators
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductB3
open MatrixKroneckerProductReflection

private theorem check_row_00 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 0*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 0 j%3 := by
  decide +kernel

private theorem check_row_01 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 1*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 1 j%3 := by
  decide +kernel

private theorem check_row_02 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 2*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 2 j%3 := by
  decide +kernel

private theorem check_row_03 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 3*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 3 j%3 := by
  decide +kernel

private theorem check_row_04 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 4*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 4 j%3 := by
  decide +kernel

private theorem check_row_05 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 5*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 5 j%3 := by
  decide +kernel

private theorem check_row_06 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 6*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 6 j%3 := by
  decide +kernel

private theorem check_row_07 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 7*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 7 j%3 := by
  decide +kernel

private theorem check_row_08 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 8*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 8 j%3 := by
  decide +kernel

private theorem check_row_09 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 9*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 9 j%3 := by
  decide +kernel

private theorem check_row_10 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 10*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 10 j%3 := by
  decide +kernel

private theorem check_row_11 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 11*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 11 j%3 := by
  decide +kernel

private theorem check_row_12 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 12*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 12 j%3 := by
  decide +kernel

private theorem check_row_13 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 13*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 13 j%3 := by
  decide +kernel

private theorem check_row_14 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 14*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 14 j%3 := by
  decide +kernel

private theorem check_row_15 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 15*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 15 j%3 := by
  decide +kernel

private theorem check_row_16 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 16*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 16 j%3 := by
  decide +kernel

private theorem check_row_17 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 17*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 17 j%3 := by
  decide +kernel

private theorem check_row_18 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 18*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 18 j%3 := by
  decide +kernel

private theorem check_row_19 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 19*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 19 j%3 := by
  decide +kernel

private theorem check_row_20 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 20*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 20 j%3 := by
  decide +kernel

private theorem check_row_21 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 21*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 21 j%3 := by
  decide +kernel

private theorem check_row_22 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 22*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 22 j%3 := by
  decide +kernel

private theorem check_row_23 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 23*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 23 j%3 := by
  decide +kernel

private theorem check_row_24 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 24*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 24 j%3 := by
  decide +kernel

private theorem check_row_25 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 25*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 25 j%3 := by
  decide +kernel

private theorem check_row_26 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 26*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 26 j%3 := by
  decide +kernel

private theorem check_row_27 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 27*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 27 j%3 := by
  decide +kernel

private theorem check_row_28 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 28*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 28 j%3 := by
  decide +kernel

private theorem check_row_29 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 29*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 29 j%3 := by
  decide +kernel

private theorem check_row_30 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 30*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 30 j%3 := by
  decide +kernel

private theorem check_row_31 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 31*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 31 j%3 := by
  decide +kernel

private theorem check_row_32 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 32*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 32 j%3 := by
  decide +kernel

private theorem check_row_33 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 33*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 33 j%3 := by
  decide +kernel

private theorem check_row_34 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 34*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 34 j%3 := by
  decide +kernel

private theorem check_row_35 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 35*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 35 j%3 := by
  decide +kernel

private theorem check_row_36 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 36*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 36 j%3 := by
  decide +kernel

private theorem check_row_37 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 37*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 37 j%3 := by
  decide +kernel

private theorem check_row_38 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 38*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 38 j%3 := by
  decide +kernel

private theorem check_row_39 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 39*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 39 j%3 := by
  decide +kernel

private theorem check_row_40 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 40*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 40 j%3 := by
  decide +kernel

private theorem check_row_41 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 41*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 41 j%3 := by
  decide +kernel

private theorem check_row_42 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 42*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 42 j%3 := by
  decide +kernel

private theorem check_row_43 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 43*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 43 j%3 := by
  decide +kernel

private theorem check_row_44 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 44*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 44 j%3 := by
  decide +kernel

private theorem check_row_45 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 45*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 45 j%3 := by
  decide +kernel

private theorem check_row_46 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 46*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 46 j%3 := by
  decide +kernel

private theorem check_row_47 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 47*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 47 j%3 := by
  decide +kernel

private theorem check_row_48 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 48*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 48 j%3 := by
  decide +kernel

private theorem check_row_49 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 49*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 49 j%3 := by
  decide +kernel

private theorem check_row_50 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 50*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 50 j%3 := by
  decide +kernel

private theorem check_row_51 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 51*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 51 j%3 := by
  decide +kernel

private theorem check_row_52 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 52*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 52 j%3 := by
  decide +kernel

private theorem check_row_53 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 53*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 53 j%3 := by
  decide +kernel

private theorem check_row_54 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 54*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 54 j%3 := by
  decide +kernel

private theorem check_row_55 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 55*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 55 j%3 := by
  decide +kernel

private theorem check_row_56 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 56*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 56 j%3 := by
  decide +kernel

private theorem check_row_57 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 57*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 57 j%3 := by
  decide +kernel

private theorem check_row_58 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 58*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 58 j%3 := by
  decide +kernel

private theorem check_row_59 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 59*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 59 j%3 := by
  decide +kernel

private theorem check_row_60 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 60*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 60 j%3 := by
  decide +kernel

private theorem check_row_61 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 61*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 61 j%3 := by
  decide +kernel

private theorem check_row_62 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 62*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 62 j%3 := by
  decide +kernel

private theorem check_row_63 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode 63*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 63 j%3 := by
  decide +kernel

theorem packed_checks : ∀ i j : Fin 64,
    (((CFSGSuzPackedBrayCacheB2.rowCode i*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit i j%3 := by
  intro i j
  fin_cases i
  · exact check_row_00 j
  · exact check_row_01 j
  · exact check_row_02 j
  · exact check_row_03 j
  · exact check_row_04 j
  · exact check_row_05 j
  · exact check_row_06 j
  · exact check_row_07 j
  · exact check_row_08 j
  · exact check_row_09 j
  · exact check_row_10 j
  · exact check_row_11 j
  · exact check_row_12 j
  · exact check_row_13 j
  · exact check_row_14 j
  · exact check_row_15 j
  · exact check_row_16 j
  · exact check_row_17 j
  · exact check_row_18 j
  · exact check_row_19 j
  · exact check_row_20 j
  · exact check_row_21 j
  · exact check_row_22 j
  · exact check_row_23 j
  · exact check_row_24 j
  · exact check_row_25 j
  · exact check_row_26 j
  · exact check_row_27 j
  · exact check_row_28 j
  · exact check_row_29 j
  · exact check_row_30 j
  · exact check_row_31 j
  · exact check_row_32 j
  · exact check_row_33 j
  · exact check_row_34 j
  · exact check_row_35 j
  · exact check_row_36 j
  · exact check_row_37 j
  · exact check_row_38 j
  · exact check_row_39 j
  · exact check_row_40 j
  · exact check_row_41 j
  · exact check_row_42 j
  · exact check_row_43 j
  · exact check_row_44 j
  · exact check_row_45 j
  · exact check_row_46 j
  · exact check_row_47 j
  · exact check_row_48 j
  · exact check_row_49 j
  · exact check_row_50 j
  · exact check_row_51 j
  · exact check_row_52 j
  · exact check_row_53 j
  · exact check_row_54 j
  · exact check_row_55 j
  · exact check_row_56 j
  · exact check_row_57 j
  · exact check_row_58 j
  · exact check_row_59 j
  · exact check_row_60 j
  · exact check_row_61 j
  · exact check_row_62 j
  · exact check_row_63 j

def matrix : Matrix (Fin 64) (Fin 64) (ZMod 3) :=
  (CFSGSuzPackedBrayProductB2.matrix)*(CFSG.Models.MatrixData.matrix 3 64 CFSG.Models.MatrixGroups.Suz.rows2)

theorem cache : matrix=CFSGSuzFirstSquareKroneckerCaches.iData.matrix 3 := by
  exact product_eq_of_data (by decide : 0<64) _ _
    CFSGSuzPackedBrayCacheB2.data CFSGSuzPackedBrayCacheB.data CFSGSuzFirstSquareKroneckerCaches.iData
    CFSGSuzPackedBrayProductB2.cache CFSGSuzPackedBrayCacheB.literal_source_binding
    (by decide : 64*(3-1)^2<512) packed_checks

end SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductB3

end

end
