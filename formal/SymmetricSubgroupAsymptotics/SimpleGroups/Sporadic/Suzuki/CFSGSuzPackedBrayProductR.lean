import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSuzPackedBrayProductAB2A
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSuzPackedBrayCacheB2
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Suzuki.CFSGSuzPackedBrayCacheR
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
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR
open MatrixKroneckerProductReflection

private theorem check_row_00 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 0*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 0 j%3 := by
  decide +kernel

private theorem check_row_01 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 1*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 1 j%3 := by
  decide +kernel

private theorem check_row_02 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 2*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 2 j%3 := by
  decide +kernel

private theorem check_row_03 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 3*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 3 j%3 := by
  decide +kernel

private theorem check_row_04 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 4*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 4 j%3 := by
  decide +kernel

private theorem check_row_05 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 5*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 5 j%3 := by
  decide +kernel

private theorem check_row_06 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 6*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 6 j%3 := by
  decide +kernel

private theorem check_row_07 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 7*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 7 j%3 := by
  decide +kernel

private theorem check_row_08 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 8*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 8 j%3 := by
  decide +kernel

private theorem check_row_09 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 9*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 9 j%3 := by
  decide +kernel

private theorem check_row_10 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 10*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 10 j%3 := by
  decide +kernel

private theorem check_row_11 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 11*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 11 j%3 := by
  decide +kernel

private theorem check_row_12 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 12*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 12 j%3 := by
  decide +kernel

private theorem check_row_13 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 13*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 13 j%3 := by
  decide +kernel

private theorem check_row_14 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 14*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 14 j%3 := by
  decide +kernel

private theorem check_row_15 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 15*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 15 j%3 := by
  decide +kernel

private theorem check_row_16 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 16*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 16 j%3 := by
  decide +kernel

private theorem check_row_17 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 17*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 17 j%3 := by
  decide +kernel

private theorem check_row_18 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 18*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 18 j%3 := by
  decide +kernel

private theorem check_row_19 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 19*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 19 j%3 := by
  decide +kernel

private theorem check_row_20 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 20*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 20 j%3 := by
  decide +kernel

private theorem check_row_21 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 21*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 21 j%3 := by
  decide +kernel

private theorem check_row_22 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 22*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 22 j%3 := by
  decide +kernel

private theorem check_row_23 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 23*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 23 j%3 := by
  decide +kernel

private theorem check_row_24 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 24*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 24 j%3 := by
  decide +kernel

private theorem check_row_25 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 25*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 25 j%3 := by
  decide +kernel

private theorem check_row_26 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 26*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 26 j%3 := by
  decide +kernel

private theorem check_row_27 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 27*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 27 j%3 := by
  decide +kernel

private theorem check_row_28 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 28*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 28 j%3 := by
  decide +kernel

private theorem check_row_29 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 29*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 29 j%3 := by
  decide +kernel

private theorem check_row_30 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 30*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 30 j%3 := by
  decide +kernel

private theorem check_row_31 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 31*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 31 j%3 := by
  decide +kernel

private theorem check_row_32 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 32*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 32 j%3 := by
  decide +kernel

private theorem check_row_33 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 33*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 33 j%3 := by
  decide +kernel

private theorem check_row_34 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 34*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 34 j%3 := by
  decide +kernel

private theorem check_row_35 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 35*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 35 j%3 := by
  decide +kernel

private theorem check_row_36 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 36*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 36 j%3 := by
  decide +kernel

private theorem check_row_37 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 37*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 37 j%3 := by
  decide +kernel

private theorem check_row_38 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 38*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 38 j%3 := by
  decide +kernel

private theorem check_row_39 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 39*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 39 j%3 := by
  decide +kernel

private theorem check_row_40 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 40*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 40 j%3 := by
  decide +kernel

private theorem check_row_41 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 41*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 41 j%3 := by
  decide +kernel

private theorem check_row_42 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 42*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 42 j%3 := by
  decide +kernel

private theorem check_row_43 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 43*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 43 j%3 := by
  decide +kernel

private theorem check_row_44 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 44*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 44 j%3 := by
  decide +kernel

private theorem check_row_45 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 45*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 45 j%3 := by
  decide +kernel

private theorem check_row_46 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 46*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 46 j%3 := by
  decide +kernel

private theorem check_row_47 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 47*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 47 j%3 := by
  decide +kernel

private theorem check_row_48 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 48*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 48 j%3 := by
  decide +kernel

private theorem check_row_49 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 49*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 49 j%3 := by
  decide +kernel

private theorem check_row_50 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 50*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 50 j%3 := by
  decide +kernel

private theorem check_row_51 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 51*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 51 j%3 := by
  decide +kernel

private theorem check_row_52 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 52*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 52 j%3 := by
  decide +kernel

private theorem check_row_53 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 53*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 53 j%3 := by
  decide +kernel

private theorem check_row_54 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 54*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 54 j%3 := by
  decide +kernel

private theorem check_row_55 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 55*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 55 j%3 := by
  decide +kernel

private theorem check_row_56 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 56*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 56 j%3 := by
  decide +kernel

private theorem check_row_57 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 57*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 57 j%3 := by
  decide +kernel

private theorem check_row_58 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 58*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 58 j%3 := by
  decide +kernel

private theorem check_row_59 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 59*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 59 j%3 := by
  decide +kernel

private theorem check_row_60 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 60*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 60 j%3 := by
  decide +kernel

private theorem check_row_61 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 61*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 61 j%3 := by
  decide +kernel

private theorem check_row_62 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 62*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 62 j%3 := by
  decide +kernel

private theorem check_row_63 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode 63*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit 63 j%3 := by
  decide +kernel

theorem packed_checks : ∀ i j : Fin 64,
    (((CFSGSuzPackedBrayCacheAB2A.rowCode i*CFSGSuzPackedBrayCacheB.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR.digit i j%3 := by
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
  (CFSGSuzPackedBrayProductAB2A.matrix)*(CFSG.Models.MatrixData.matrix 3 64 CFSG.Models.MatrixGroups.Suz.rows2)

theorem cache : matrix=CFSGSuzPackedBrayCacheR.data.matrix 3 := by
  exact product_eq_of_data (by decide : 0<64) _ _
    CFSGSuzPackedBrayCacheAB2A.data CFSGSuzPackedBrayCacheB.data CFSGSuzPackedBrayCacheR.data
    CFSGSuzPackedBrayProductAB2A.cache CFSGSuzPackedBrayCacheB.literal_source_binding
    (by decide : 64*(3-1)^2<512) packed_checks

end SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR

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
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR2
open MatrixKroneckerProductReflection

private theorem check_row_00 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 0*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 0 j%3 := by
  decide +kernel

private theorem check_row_01 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 1*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 1 j%3 := by
  decide +kernel

private theorem check_row_02 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 2*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 2 j%3 := by
  decide +kernel

private theorem check_row_03 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 3*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 3 j%3 := by
  decide +kernel

private theorem check_row_04 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 4*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 4 j%3 := by
  decide +kernel

private theorem check_row_05 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 5*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 5 j%3 := by
  decide +kernel

private theorem check_row_06 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 6*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 6 j%3 := by
  decide +kernel

private theorem check_row_07 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 7*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 7 j%3 := by
  decide +kernel

private theorem check_row_08 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 8*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 8 j%3 := by
  decide +kernel

private theorem check_row_09 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 9*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 9 j%3 := by
  decide +kernel

private theorem check_row_10 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 10*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 10 j%3 := by
  decide +kernel

private theorem check_row_11 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 11*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 11 j%3 := by
  decide +kernel

private theorem check_row_12 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 12*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 12 j%3 := by
  decide +kernel

private theorem check_row_13 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 13*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 13 j%3 := by
  decide +kernel

private theorem check_row_14 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 14*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 14 j%3 := by
  decide +kernel

private theorem check_row_15 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 15*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 15 j%3 := by
  decide +kernel

private theorem check_row_16 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 16*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 16 j%3 := by
  decide +kernel

private theorem check_row_17 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 17*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 17 j%3 := by
  decide +kernel

private theorem check_row_18 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 18*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 18 j%3 := by
  decide +kernel

private theorem check_row_19 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 19*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 19 j%3 := by
  decide +kernel

private theorem check_row_20 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 20*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 20 j%3 := by
  decide +kernel

private theorem check_row_21 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 21*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 21 j%3 := by
  decide +kernel

private theorem check_row_22 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 22*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 22 j%3 := by
  decide +kernel

private theorem check_row_23 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 23*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 23 j%3 := by
  decide +kernel

private theorem check_row_24 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 24*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 24 j%3 := by
  decide +kernel

private theorem check_row_25 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 25*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 25 j%3 := by
  decide +kernel

private theorem check_row_26 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 26*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 26 j%3 := by
  decide +kernel

private theorem check_row_27 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 27*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 27 j%3 := by
  decide +kernel

private theorem check_row_28 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 28*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 28 j%3 := by
  decide +kernel

private theorem check_row_29 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 29*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 29 j%3 := by
  decide +kernel

private theorem check_row_30 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 30*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 30 j%3 := by
  decide +kernel

private theorem check_row_31 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 31*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 31 j%3 := by
  decide +kernel

private theorem check_row_32 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 32*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 32 j%3 := by
  decide +kernel

private theorem check_row_33 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 33*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 33 j%3 := by
  decide +kernel

private theorem check_row_34 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 34*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 34 j%3 := by
  decide +kernel

private theorem check_row_35 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 35*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 35 j%3 := by
  decide +kernel

private theorem check_row_36 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 36*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 36 j%3 := by
  decide +kernel

private theorem check_row_37 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 37*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 37 j%3 := by
  decide +kernel

private theorem check_row_38 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 38*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 38 j%3 := by
  decide +kernel

private theorem check_row_39 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 39*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 39 j%3 := by
  decide +kernel

private theorem check_row_40 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 40*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 40 j%3 := by
  decide +kernel

private theorem check_row_41 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 41*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 41 j%3 := by
  decide +kernel

private theorem check_row_42 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 42*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 42 j%3 := by
  decide +kernel

private theorem check_row_43 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 43*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 43 j%3 := by
  decide +kernel

private theorem check_row_44 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 44*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 44 j%3 := by
  decide +kernel

private theorem check_row_45 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 45*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 45 j%3 := by
  decide +kernel

private theorem check_row_46 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 46*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 46 j%3 := by
  decide +kernel

private theorem check_row_47 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 47*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 47 j%3 := by
  decide +kernel

private theorem check_row_48 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 48*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 48 j%3 := by
  decide +kernel

private theorem check_row_49 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 49*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 49 j%3 := by
  decide +kernel

private theorem check_row_50 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 50*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 50 j%3 := by
  decide +kernel

private theorem check_row_51 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 51*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 51 j%3 := by
  decide +kernel

private theorem check_row_52 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 52*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 52 j%3 := by
  decide +kernel

private theorem check_row_53 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 53*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 53 j%3 := by
  decide +kernel

private theorem check_row_54 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 54*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 54 j%3 := by
  decide +kernel

private theorem check_row_55 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 55*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 55 j%3 := by
  decide +kernel

private theorem check_row_56 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 56*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 56 j%3 := by
  decide +kernel

private theorem check_row_57 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 57*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 57 j%3 := by
  decide +kernel

private theorem check_row_58 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 58*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 58 j%3 := by
  decide +kernel

private theorem check_row_59 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 59*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 59 j%3 := by
  decide +kernel

private theorem check_row_60 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 60*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 60 j%3 := by
  decide +kernel

private theorem check_row_61 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 61*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 61 j%3 := by
  decide +kernel

private theorem check_row_62 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 62*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 62 j%3 := by
  decide +kernel

private theorem check_row_63 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode 63*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit 63 j%3 := by
  decide +kernel

theorem packed_checks : ∀ i j : Fin 64,
    (((CFSGSuzPackedBrayCacheR.rowCode i*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR2.digit i j%3 := by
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
  (CFSGSuzPackedBrayProductR.matrix)*(CFSGSuzPackedBrayProductR.matrix)

theorem cache : matrix=CFSGSuzPackedBrayCacheR2.data.matrix 3 := by
  exact product_eq_of_data (by decide : 0<64) _ _
    CFSGSuzPackedBrayCacheR.data CFSGSuzPackedBrayCacheR.data CFSGSuzPackedBrayCacheR2.data
    CFSGSuzPackedBrayProductR.cache CFSGSuzPackedBrayProductR.cache
    (by decide : 64*(3-1)^2<512) packed_checks

end SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR2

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
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR4
open MatrixKroneckerProductReflection

private theorem check_row_00 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 0*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 0 j%3 := by
  decide +kernel

private theorem check_row_01 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 1*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 1 j%3 := by
  decide +kernel

private theorem check_row_02 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 2*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 2 j%3 := by
  decide +kernel

private theorem check_row_03 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 3*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 3 j%3 := by
  decide +kernel

private theorem check_row_04 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 4*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 4 j%3 := by
  decide +kernel

private theorem check_row_05 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 5*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 5 j%3 := by
  decide +kernel

private theorem check_row_06 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 6*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 6 j%3 := by
  decide +kernel

private theorem check_row_07 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 7*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 7 j%3 := by
  decide +kernel

private theorem check_row_08 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 8*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 8 j%3 := by
  decide +kernel

private theorem check_row_09 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 9*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 9 j%3 := by
  decide +kernel

private theorem check_row_10 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 10*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 10 j%3 := by
  decide +kernel

private theorem check_row_11 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 11*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 11 j%3 := by
  decide +kernel

private theorem check_row_12 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 12*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 12 j%3 := by
  decide +kernel

private theorem check_row_13 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 13*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 13 j%3 := by
  decide +kernel

private theorem check_row_14 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 14*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 14 j%3 := by
  decide +kernel

private theorem check_row_15 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 15*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 15 j%3 := by
  decide +kernel

private theorem check_row_16 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 16*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 16 j%3 := by
  decide +kernel

private theorem check_row_17 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 17*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 17 j%3 := by
  decide +kernel

private theorem check_row_18 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 18*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 18 j%3 := by
  decide +kernel

private theorem check_row_19 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 19*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 19 j%3 := by
  decide +kernel

private theorem check_row_20 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 20*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 20 j%3 := by
  decide +kernel

private theorem check_row_21 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 21*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 21 j%3 := by
  decide +kernel

private theorem check_row_22 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 22*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 22 j%3 := by
  decide +kernel

private theorem check_row_23 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 23*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 23 j%3 := by
  decide +kernel

private theorem check_row_24 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 24*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 24 j%3 := by
  decide +kernel

private theorem check_row_25 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 25*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 25 j%3 := by
  decide +kernel

private theorem check_row_26 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 26*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 26 j%3 := by
  decide +kernel

private theorem check_row_27 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 27*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 27 j%3 := by
  decide +kernel

private theorem check_row_28 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 28*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 28 j%3 := by
  decide +kernel

private theorem check_row_29 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 29*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 29 j%3 := by
  decide +kernel

private theorem check_row_30 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 30*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 30 j%3 := by
  decide +kernel

private theorem check_row_31 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 31*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 31 j%3 := by
  decide +kernel

private theorem check_row_32 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 32*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 32 j%3 := by
  decide +kernel

private theorem check_row_33 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 33*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 33 j%3 := by
  decide +kernel

private theorem check_row_34 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 34*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 34 j%3 := by
  decide +kernel

private theorem check_row_35 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 35*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 35 j%3 := by
  decide +kernel

private theorem check_row_36 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 36*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 36 j%3 := by
  decide +kernel

private theorem check_row_37 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 37*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 37 j%3 := by
  decide +kernel

private theorem check_row_38 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 38*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 38 j%3 := by
  decide +kernel

private theorem check_row_39 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 39*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 39 j%3 := by
  decide +kernel

private theorem check_row_40 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 40*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 40 j%3 := by
  decide +kernel

private theorem check_row_41 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 41*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 41 j%3 := by
  decide +kernel

private theorem check_row_42 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 42*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 42 j%3 := by
  decide +kernel

private theorem check_row_43 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 43*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 43 j%3 := by
  decide +kernel

private theorem check_row_44 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 44*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 44 j%3 := by
  decide +kernel

private theorem check_row_45 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 45*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 45 j%3 := by
  decide +kernel

private theorem check_row_46 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 46*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 46 j%3 := by
  decide +kernel

private theorem check_row_47 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 47*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 47 j%3 := by
  decide +kernel

private theorem check_row_48 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 48*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 48 j%3 := by
  decide +kernel

private theorem check_row_49 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 49*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 49 j%3 := by
  decide +kernel

private theorem check_row_50 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 50*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 50 j%3 := by
  decide +kernel

private theorem check_row_51 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 51*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 51 j%3 := by
  decide +kernel

private theorem check_row_52 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 52*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 52 j%3 := by
  decide +kernel

private theorem check_row_53 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 53*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 53 j%3 := by
  decide +kernel

private theorem check_row_54 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 54*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 54 j%3 := by
  decide +kernel

private theorem check_row_55 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 55*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 55 j%3 := by
  decide +kernel

private theorem check_row_56 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 56*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 56 j%3 := by
  decide +kernel

private theorem check_row_57 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 57*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 57 j%3 := by
  decide +kernel

private theorem check_row_58 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 58*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 58 j%3 := by
  decide +kernel

private theorem check_row_59 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 59*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 59 j%3 := by
  decide +kernel

private theorem check_row_60 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 60*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 60 j%3 := by
  decide +kernel

private theorem check_row_61 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 61*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 61 j%3 := by
  decide +kernel

private theorem check_row_62 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 62*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 62 j%3 := by
  decide +kernel

private theorem check_row_63 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode 63*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit 63 j%3 := by
  decide +kernel

theorem packed_checks : ∀ i j : Fin 64,
    (((CFSGSuzPackedBrayCacheR2.rowCode i*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR4.digit i j%3 := by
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
  (CFSGSuzPackedBrayProductR2.matrix)*(CFSGSuzPackedBrayProductR2.matrix)

theorem cache : matrix=CFSGSuzPackedBrayCacheR4.data.matrix 3 := by
  exact product_eq_of_data (by decide : 0<64) _ _
    CFSGSuzPackedBrayCacheR2.data CFSGSuzPackedBrayCacheR2.data CFSGSuzPackedBrayCacheR4.data
    CFSGSuzPackedBrayProductR2.cache CFSGSuzPackedBrayProductR2.cache
    (by decide : 64*(3-1)^2<512) packed_checks

end SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR4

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
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR8
open MatrixKroneckerProductReflection

private theorem check_row_00 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 0*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 0 j%3 := by
  decide +kernel

private theorem check_row_01 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 1*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 1 j%3 := by
  decide +kernel

private theorem check_row_02 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 2*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 2 j%3 := by
  decide +kernel

private theorem check_row_03 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 3*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 3 j%3 := by
  decide +kernel

private theorem check_row_04 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 4*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 4 j%3 := by
  decide +kernel

private theorem check_row_05 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 5*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 5 j%3 := by
  decide +kernel

private theorem check_row_06 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 6*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 6 j%3 := by
  decide +kernel

private theorem check_row_07 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 7*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 7 j%3 := by
  decide +kernel

private theorem check_row_08 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 8*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 8 j%3 := by
  decide +kernel

private theorem check_row_09 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 9*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 9 j%3 := by
  decide +kernel

private theorem check_row_10 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 10*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 10 j%3 := by
  decide +kernel

private theorem check_row_11 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 11*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 11 j%3 := by
  decide +kernel

private theorem check_row_12 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 12*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 12 j%3 := by
  decide +kernel

private theorem check_row_13 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 13*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 13 j%3 := by
  decide +kernel

private theorem check_row_14 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 14*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 14 j%3 := by
  decide +kernel

private theorem check_row_15 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 15*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 15 j%3 := by
  decide +kernel

private theorem check_row_16 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 16*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 16 j%3 := by
  decide +kernel

private theorem check_row_17 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 17*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 17 j%3 := by
  decide +kernel

private theorem check_row_18 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 18*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 18 j%3 := by
  decide +kernel

private theorem check_row_19 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 19*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 19 j%3 := by
  decide +kernel

private theorem check_row_20 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 20*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 20 j%3 := by
  decide +kernel

private theorem check_row_21 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 21*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 21 j%3 := by
  decide +kernel

private theorem check_row_22 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 22*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 22 j%3 := by
  decide +kernel

private theorem check_row_23 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 23*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 23 j%3 := by
  decide +kernel

private theorem check_row_24 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 24*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 24 j%3 := by
  decide +kernel

private theorem check_row_25 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 25*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 25 j%3 := by
  decide +kernel

private theorem check_row_26 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 26*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 26 j%3 := by
  decide +kernel

private theorem check_row_27 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 27*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 27 j%3 := by
  decide +kernel

private theorem check_row_28 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 28*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 28 j%3 := by
  decide +kernel

private theorem check_row_29 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 29*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 29 j%3 := by
  decide +kernel

private theorem check_row_30 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 30*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 30 j%3 := by
  decide +kernel

private theorem check_row_31 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 31*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 31 j%3 := by
  decide +kernel

private theorem check_row_32 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 32*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 32 j%3 := by
  decide +kernel

private theorem check_row_33 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 33*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 33 j%3 := by
  decide +kernel

private theorem check_row_34 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 34*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 34 j%3 := by
  decide +kernel

private theorem check_row_35 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 35*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 35 j%3 := by
  decide +kernel

private theorem check_row_36 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 36*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 36 j%3 := by
  decide +kernel

private theorem check_row_37 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 37*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 37 j%3 := by
  decide +kernel

private theorem check_row_38 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 38*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 38 j%3 := by
  decide +kernel

private theorem check_row_39 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 39*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 39 j%3 := by
  decide +kernel

private theorem check_row_40 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 40*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 40 j%3 := by
  decide +kernel

private theorem check_row_41 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 41*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 41 j%3 := by
  decide +kernel

private theorem check_row_42 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 42*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 42 j%3 := by
  decide +kernel

private theorem check_row_43 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 43*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 43 j%3 := by
  decide +kernel

private theorem check_row_44 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 44*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 44 j%3 := by
  decide +kernel

private theorem check_row_45 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 45*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 45 j%3 := by
  decide +kernel

private theorem check_row_46 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 46*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 46 j%3 := by
  decide +kernel

private theorem check_row_47 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 47*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 47 j%3 := by
  decide +kernel

private theorem check_row_48 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 48*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 48 j%3 := by
  decide +kernel

private theorem check_row_49 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 49*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 49 j%3 := by
  decide +kernel

private theorem check_row_50 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 50*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 50 j%3 := by
  decide +kernel

private theorem check_row_51 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 51*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 51 j%3 := by
  decide +kernel

private theorem check_row_52 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 52*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 52 j%3 := by
  decide +kernel

private theorem check_row_53 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 53*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 53 j%3 := by
  decide +kernel

private theorem check_row_54 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 54*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 54 j%3 := by
  decide +kernel

private theorem check_row_55 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 55*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 55 j%3 := by
  decide +kernel

private theorem check_row_56 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 56*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 56 j%3 := by
  decide +kernel

private theorem check_row_57 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 57*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 57 j%3 := by
  decide +kernel

private theorem check_row_58 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 58*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 58 j%3 := by
  decide +kernel

private theorem check_row_59 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 59*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 59 j%3 := by
  decide +kernel

private theorem check_row_60 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 60*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 60 j%3 := by
  decide +kernel

private theorem check_row_61 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 61*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 61 j%3 := by
  decide +kernel

private theorem check_row_62 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 62*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 62 j%3 := by
  decide +kernel

private theorem check_row_63 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode 63*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit 63 j%3 := by
  decide +kernel

theorem packed_checks : ∀ i j : Fin 64,
    (((CFSGSuzPackedBrayCacheR4.rowCode i*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR8.digit i j%3 := by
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
  (CFSGSuzPackedBrayProductR4.matrix)*(CFSGSuzPackedBrayProductR4.matrix)

theorem cache : matrix=CFSGSuzPackedBrayCacheR8.data.matrix 3 := by
  exact product_eq_of_data (by decide : 0<64) _ _
    CFSGSuzPackedBrayCacheR4.data CFSGSuzPackedBrayCacheR4.data CFSGSuzPackedBrayCacheR8.data
    CFSGSuzPackedBrayProductR4.cache CFSGSuzPackedBrayProductR4.cache
    (by decide : 64*(3-1)^2<512) packed_checks

end SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR8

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
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR12
open MatrixKroneckerProductReflection

private theorem check_row_00 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 0*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 0 j%3 := by
  decide +kernel

private theorem check_row_01 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 1*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 1 j%3 := by
  decide +kernel

private theorem check_row_02 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 2*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 2 j%3 := by
  decide +kernel

private theorem check_row_03 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 3*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 3 j%3 := by
  decide +kernel

private theorem check_row_04 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 4*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 4 j%3 := by
  decide +kernel

private theorem check_row_05 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 5*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 5 j%3 := by
  decide +kernel

private theorem check_row_06 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 6*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 6 j%3 := by
  decide +kernel

private theorem check_row_07 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 7*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 7 j%3 := by
  decide +kernel

private theorem check_row_08 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 8*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 8 j%3 := by
  decide +kernel

private theorem check_row_09 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 9*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 9 j%3 := by
  decide +kernel

private theorem check_row_10 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 10*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 10 j%3 := by
  decide +kernel

private theorem check_row_11 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 11*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 11 j%3 := by
  decide +kernel

private theorem check_row_12 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 12*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 12 j%3 := by
  decide +kernel

private theorem check_row_13 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 13*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 13 j%3 := by
  decide +kernel

private theorem check_row_14 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 14*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 14 j%3 := by
  decide +kernel

private theorem check_row_15 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 15*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 15 j%3 := by
  decide +kernel

private theorem check_row_16 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 16*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 16 j%3 := by
  decide +kernel

private theorem check_row_17 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 17*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 17 j%3 := by
  decide +kernel

private theorem check_row_18 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 18*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 18 j%3 := by
  decide +kernel

private theorem check_row_19 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 19*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 19 j%3 := by
  decide +kernel

private theorem check_row_20 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 20*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 20 j%3 := by
  decide +kernel

private theorem check_row_21 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 21*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 21 j%3 := by
  decide +kernel

private theorem check_row_22 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 22*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 22 j%3 := by
  decide +kernel

private theorem check_row_23 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 23*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 23 j%3 := by
  decide +kernel

private theorem check_row_24 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 24*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 24 j%3 := by
  decide +kernel

private theorem check_row_25 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 25*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 25 j%3 := by
  decide +kernel

private theorem check_row_26 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 26*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 26 j%3 := by
  decide +kernel

private theorem check_row_27 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 27*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 27 j%3 := by
  decide +kernel

private theorem check_row_28 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 28*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 28 j%3 := by
  decide +kernel

private theorem check_row_29 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 29*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 29 j%3 := by
  decide +kernel

private theorem check_row_30 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 30*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 30 j%3 := by
  decide +kernel

private theorem check_row_31 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 31*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 31 j%3 := by
  decide +kernel

private theorem check_row_32 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 32*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 32 j%3 := by
  decide +kernel

private theorem check_row_33 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 33*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 33 j%3 := by
  decide +kernel

private theorem check_row_34 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 34*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 34 j%3 := by
  decide +kernel

private theorem check_row_35 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 35*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 35 j%3 := by
  decide +kernel

private theorem check_row_36 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 36*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 36 j%3 := by
  decide +kernel

private theorem check_row_37 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 37*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 37 j%3 := by
  decide +kernel

private theorem check_row_38 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 38*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 38 j%3 := by
  decide +kernel

private theorem check_row_39 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 39*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 39 j%3 := by
  decide +kernel

private theorem check_row_40 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 40*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 40 j%3 := by
  decide +kernel

private theorem check_row_41 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 41*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 41 j%3 := by
  decide +kernel

private theorem check_row_42 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 42*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 42 j%3 := by
  decide +kernel

private theorem check_row_43 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 43*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 43 j%3 := by
  decide +kernel

private theorem check_row_44 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 44*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 44 j%3 := by
  decide +kernel

private theorem check_row_45 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 45*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 45 j%3 := by
  decide +kernel

private theorem check_row_46 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 46*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 46 j%3 := by
  decide +kernel

private theorem check_row_47 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 47*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 47 j%3 := by
  decide +kernel

private theorem check_row_48 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 48*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 48 j%3 := by
  decide +kernel

private theorem check_row_49 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 49*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 49 j%3 := by
  decide +kernel

private theorem check_row_50 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 50*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 50 j%3 := by
  decide +kernel

private theorem check_row_51 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 51*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 51 j%3 := by
  decide +kernel

private theorem check_row_52 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 52*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 52 j%3 := by
  decide +kernel

private theorem check_row_53 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 53*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 53 j%3 := by
  decide +kernel

private theorem check_row_54 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 54*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 54 j%3 := by
  decide +kernel

private theorem check_row_55 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 55*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 55 j%3 := by
  decide +kernel

private theorem check_row_56 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 56*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 56 j%3 := by
  decide +kernel

private theorem check_row_57 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 57*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 57 j%3 := by
  decide +kernel

private theorem check_row_58 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 58*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 58 j%3 := by
  decide +kernel

private theorem check_row_59 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 59*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 59 j%3 := by
  decide +kernel

private theorem check_row_60 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 60*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 60 j%3 := by
  decide +kernel

private theorem check_row_61 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 61*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 61 j%3 := by
  decide +kernel

private theorem check_row_62 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 62*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 62 j%3 := by
  decide +kernel

private theorem check_row_63 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode 63*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit 63 j%3 := by
  decide +kernel

theorem packed_checks : ∀ i j : Fin 64,
    (((CFSGSuzPackedBrayCacheR8.rowCode i*CFSGSuzPackedBrayCacheR4.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR12.digit i j%3 := by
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
  (CFSGSuzPackedBrayProductR8.matrix)*(CFSGSuzPackedBrayProductR4.matrix)

theorem cache : matrix=CFSGSuzPackedBrayCacheR12.data.matrix 3 := by
  exact product_eq_of_data (by decide : 0<64) _ _
    CFSGSuzPackedBrayCacheR8.data CFSGSuzPackedBrayCacheR4.data CFSGSuzPackedBrayCacheR12.data
    CFSGSuzPackedBrayProductR8.cache CFSGSuzPackedBrayProductR4.cache
    (by decide : 64*(3-1)^2<512) packed_checks

end SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR12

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
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR14
open MatrixKroneckerProductReflection

private theorem check_row_00 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 0*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 0 j%3 := by
  decide +kernel

private theorem check_row_01 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 1*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 1 j%3 := by
  decide +kernel

private theorem check_row_02 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 2*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 2 j%3 := by
  decide +kernel

private theorem check_row_03 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 3*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 3 j%3 := by
  decide +kernel

private theorem check_row_04 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 4*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 4 j%3 := by
  decide +kernel

private theorem check_row_05 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 5*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 5 j%3 := by
  decide +kernel

private theorem check_row_06 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 6*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 6 j%3 := by
  decide +kernel

private theorem check_row_07 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 7*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 7 j%3 := by
  decide +kernel

private theorem check_row_08 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 8*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 8 j%3 := by
  decide +kernel

private theorem check_row_09 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 9*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 9 j%3 := by
  decide +kernel

private theorem check_row_10 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 10*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 10 j%3 := by
  decide +kernel

private theorem check_row_11 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 11*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 11 j%3 := by
  decide +kernel

private theorem check_row_12 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 12*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 12 j%3 := by
  decide +kernel

private theorem check_row_13 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 13*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 13 j%3 := by
  decide +kernel

private theorem check_row_14 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 14*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 14 j%3 := by
  decide +kernel

private theorem check_row_15 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 15*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 15 j%3 := by
  decide +kernel

private theorem check_row_16 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 16*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 16 j%3 := by
  decide +kernel

private theorem check_row_17 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 17*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 17 j%3 := by
  decide +kernel

private theorem check_row_18 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 18*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 18 j%3 := by
  decide +kernel

private theorem check_row_19 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 19*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 19 j%3 := by
  decide +kernel

private theorem check_row_20 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 20*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 20 j%3 := by
  decide +kernel

private theorem check_row_21 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 21*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 21 j%3 := by
  decide +kernel

private theorem check_row_22 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 22*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 22 j%3 := by
  decide +kernel

private theorem check_row_23 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 23*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 23 j%3 := by
  decide +kernel

private theorem check_row_24 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 24*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 24 j%3 := by
  decide +kernel

private theorem check_row_25 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 25*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 25 j%3 := by
  decide +kernel

private theorem check_row_26 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 26*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 26 j%3 := by
  decide +kernel

private theorem check_row_27 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 27*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 27 j%3 := by
  decide +kernel

private theorem check_row_28 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 28*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 28 j%3 := by
  decide +kernel

private theorem check_row_29 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 29*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 29 j%3 := by
  decide +kernel

private theorem check_row_30 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 30*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 30 j%3 := by
  decide +kernel

private theorem check_row_31 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 31*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 31 j%3 := by
  decide +kernel

private theorem check_row_32 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 32*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 32 j%3 := by
  decide +kernel

private theorem check_row_33 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 33*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 33 j%3 := by
  decide +kernel

private theorem check_row_34 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 34*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 34 j%3 := by
  decide +kernel

private theorem check_row_35 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 35*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 35 j%3 := by
  decide +kernel

private theorem check_row_36 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 36*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 36 j%3 := by
  decide +kernel

private theorem check_row_37 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 37*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 37 j%3 := by
  decide +kernel

private theorem check_row_38 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 38*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 38 j%3 := by
  decide +kernel

private theorem check_row_39 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 39*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 39 j%3 := by
  decide +kernel

private theorem check_row_40 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 40*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 40 j%3 := by
  decide +kernel

private theorem check_row_41 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 41*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 41 j%3 := by
  decide +kernel

private theorem check_row_42 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 42*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 42 j%3 := by
  decide +kernel

private theorem check_row_43 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 43*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 43 j%3 := by
  decide +kernel

private theorem check_row_44 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 44*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 44 j%3 := by
  decide +kernel

private theorem check_row_45 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 45*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 45 j%3 := by
  decide +kernel

private theorem check_row_46 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 46*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 46 j%3 := by
  decide +kernel

private theorem check_row_47 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 47*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 47 j%3 := by
  decide +kernel

private theorem check_row_48 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 48*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 48 j%3 := by
  decide +kernel

private theorem check_row_49 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 49*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 49 j%3 := by
  decide +kernel

private theorem check_row_50 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 50*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 50 j%3 := by
  decide +kernel

private theorem check_row_51 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 51*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 51 j%3 := by
  decide +kernel

private theorem check_row_52 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 52*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 52 j%3 := by
  decide +kernel

private theorem check_row_53 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 53*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 53 j%3 := by
  decide +kernel

private theorem check_row_54 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 54*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 54 j%3 := by
  decide +kernel

private theorem check_row_55 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 55*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 55 j%3 := by
  decide +kernel

private theorem check_row_56 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 56*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 56 j%3 := by
  decide +kernel

private theorem check_row_57 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 57*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 57 j%3 := by
  decide +kernel

private theorem check_row_58 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 58*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 58 j%3 := by
  decide +kernel

private theorem check_row_59 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 59*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 59 j%3 := by
  decide +kernel

private theorem check_row_60 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 60*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 60 j%3 := by
  decide +kernel

private theorem check_row_61 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 61*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 61 j%3 := by
  decide +kernel

private theorem check_row_62 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 62*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 62 j%3 := by
  decide +kernel

private theorem check_row_63 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode 63*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit 63 j%3 := by
  decide +kernel

theorem packed_checks : ∀ i j : Fin 64,
    (((CFSGSuzPackedBrayCacheR12.rowCode i*CFSGSuzPackedBrayCacheR2.columnCode j)/512^63)%512)%3=CFSGSuzPackedBrayCacheR14.digit i j%3 := by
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
  (CFSGSuzPackedBrayProductR12.matrix)*(CFSGSuzPackedBrayProductR2.matrix)

theorem cache : matrix=CFSGSuzPackedBrayCacheR14.data.matrix 3 := by
  exact product_eq_of_data (by decide : 0<64) _ _
    CFSGSuzPackedBrayCacheR12.data CFSGSuzPackedBrayCacheR2.data CFSGSuzPackedBrayCacheR14.data
    CFSGSuzPackedBrayProductR12.cache CFSGSuzPackedBrayProductR2.cache
    (by decide : 64*(3-1)^2<512) packed_checks

end SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR14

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
namespace SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR15
open MatrixKroneckerProductReflection

private theorem check_row_00 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 0*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 0 j%3 := by
  decide +kernel

private theorem check_row_01 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 1*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 1 j%3 := by
  decide +kernel

private theorem check_row_02 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 2*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 2 j%3 := by
  decide +kernel

private theorem check_row_03 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 3*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 3 j%3 := by
  decide +kernel

private theorem check_row_04 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 4*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 4 j%3 := by
  decide +kernel

private theorem check_row_05 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 5*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 5 j%3 := by
  decide +kernel

private theorem check_row_06 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 6*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 6 j%3 := by
  decide +kernel

private theorem check_row_07 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 7*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 7 j%3 := by
  decide +kernel

private theorem check_row_08 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 8*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 8 j%3 := by
  decide +kernel

private theorem check_row_09 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 9*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 9 j%3 := by
  decide +kernel

private theorem check_row_10 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 10*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 10 j%3 := by
  decide +kernel

private theorem check_row_11 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 11*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 11 j%3 := by
  decide +kernel

private theorem check_row_12 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 12*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 12 j%3 := by
  decide +kernel

private theorem check_row_13 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 13*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 13 j%3 := by
  decide +kernel

private theorem check_row_14 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 14*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 14 j%3 := by
  decide +kernel

private theorem check_row_15 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 15*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 15 j%3 := by
  decide +kernel

private theorem check_row_16 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 16*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 16 j%3 := by
  decide +kernel

private theorem check_row_17 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 17*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 17 j%3 := by
  decide +kernel

private theorem check_row_18 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 18*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 18 j%3 := by
  decide +kernel

private theorem check_row_19 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 19*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 19 j%3 := by
  decide +kernel

private theorem check_row_20 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 20*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 20 j%3 := by
  decide +kernel

private theorem check_row_21 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 21*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 21 j%3 := by
  decide +kernel

private theorem check_row_22 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 22*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 22 j%3 := by
  decide +kernel

private theorem check_row_23 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 23*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 23 j%3 := by
  decide +kernel

private theorem check_row_24 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 24*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 24 j%3 := by
  decide +kernel

private theorem check_row_25 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 25*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 25 j%3 := by
  decide +kernel

private theorem check_row_26 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 26*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 26 j%3 := by
  decide +kernel

private theorem check_row_27 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 27*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 27 j%3 := by
  decide +kernel

private theorem check_row_28 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 28*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 28 j%3 := by
  decide +kernel

private theorem check_row_29 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 29*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 29 j%3 := by
  decide +kernel

private theorem check_row_30 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 30*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 30 j%3 := by
  decide +kernel

private theorem check_row_31 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 31*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 31 j%3 := by
  decide +kernel

private theorem check_row_32 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 32*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 32 j%3 := by
  decide +kernel

private theorem check_row_33 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 33*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 33 j%3 := by
  decide +kernel

private theorem check_row_34 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 34*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 34 j%3 := by
  decide +kernel

private theorem check_row_35 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 35*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 35 j%3 := by
  decide +kernel

private theorem check_row_36 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 36*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 36 j%3 := by
  decide +kernel

private theorem check_row_37 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 37*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 37 j%3 := by
  decide +kernel

private theorem check_row_38 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 38*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 38 j%3 := by
  decide +kernel

private theorem check_row_39 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 39*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 39 j%3 := by
  decide +kernel

private theorem check_row_40 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 40*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 40 j%3 := by
  decide +kernel

private theorem check_row_41 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 41*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 41 j%3 := by
  decide +kernel

private theorem check_row_42 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 42*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 42 j%3 := by
  decide +kernel

private theorem check_row_43 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 43*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 43 j%3 := by
  decide +kernel

private theorem check_row_44 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 44*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 44 j%3 := by
  decide +kernel

private theorem check_row_45 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 45*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 45 j%3 := by
  decide +kernel

private theorem check_row_46 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 46*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 46 j%3 := by
  decide +kernel

private theorem check_row_47 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 47*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 47 j%3 := by
  decide +kernel

private theorem check_row_48 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 48*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 48 j%3 := by
  decide +kernel

private theorem check_row_49 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 49*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 49 j%3 := by
  decide +kernel

private theorem check_row_50 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 50*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 50 j%3 := by
  decide +kernel

private theorem check_row_51 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 51*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 51 j%3 := by
  decide +kernel

private theorem check_row_52 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 52*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 52 j%3 := by
  decide +kernel

private theorem check_row_53 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 53*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 53 j%3 := by
  decide +kernel

private theorem check_row_54 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 54*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 54 j%3 := by
  decide +kernel

private theorem check_row_55 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 55*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 55 j%3 := by
  decide +kernel

private theorem check_row_56 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 56*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 56 j%3 := by
  decide +kernel

private theorem check_row_57 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 57*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 57 j%3 := by
  decide +kernel

private theorem check_row_58 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 58*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 58 j%3 := by
  decide +kernel

private theorem check_row_59 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 59*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 59 j%3 := by
  decide +kernel

private theorem check_row_60 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 60*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 60 j%3 := by
  decide +kernel

private theorem check_row_61 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 61*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 61 j%3 := by
  decide +kernel

private theorem check_row_62 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 62*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 62 j%3 := by
  decide +kernel

private theorem check_row_63 : ∀ j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode 63*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit 63 j%3 := by
  decide +kernel

theorem packed_checks : ∀ i j : Fin 64,
    (((CFSGSuzPackedBrayCacheR14.rowCode i*CFSGSuzPackedBrayCacheR.columnCode j)/512^63)%512)%3=CFSGSuzFirstSquareKroneckerCaches.iDigit i j%3 := by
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
  (CFSGSuzPackedBrayProductR14.matrix)*(CFSGSuzPackedBrayProductR.matrix)

theorem cache : matrix=CFSGSuzFirstSquareKroneckerCaches.iData.matrix 3 := by
  exact product_eq_of_data (by decide : 0<64) _ _
    CFSGSuzPackedBrayCacheR14.data CFSGSuzPackedBrayCacheR.data CFSGSuzFirstSquareKroneckerCaches.iData
    CFSGSuzPackedBrayProductR14.cache CFSGSuzPackedBrayProductR.cache
    (by decide : 64*(3-1)^2<512) packed_checks

end SymmetricSubgroupAsymptotics.CFSGSuzPackedBrayProductR15

end

end
