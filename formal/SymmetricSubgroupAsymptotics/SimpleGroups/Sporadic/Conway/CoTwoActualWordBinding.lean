import CFSG.Sporadic.Co2
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.SmallF2PositiveWordBinding

/-! Projection-only specialization. No tactic simplifies or rewrites a
concrete group, matrix, coercion or word. All four field proofs are rfl. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CoTwoActualWordBinding
open CFSG.Sporadic.SmallF2
abbrev D : CFSG.Sporadic.SmallF2.Native.VecData :=
  { CFSG.Sporadic.Co2.Native.co2Data with d := 22 }

theorem data_eq : D = CFSG.Sporadic.Co2.Native.co2Data := rfl
abbrev Model := J D
abbrev r : Model := r0 D * r1 D

theorem a_square : a D ^ 2 = 1 :=
  SmallF2PositiveWordBinding.a_power CFSG.Sporadic.Co2.co2Facts.toBaseFacts

theorem b_fifth : b D ^ 5 = 1 :=
  SmallF2PositiveWordBinding.b_power CFSG.Sporadic.Co2.co2Facts.toBaseFacts

theorem positive_word :
    r = a D * b D ^ 3 * a D * b D * a D * b D ^ 2 :=
  SmallF2PositiveWordBinding.positive_group CFSG.Sporadic.Co2.co2Facts.toBaseFacts
    rfl rfl rfl rfl

theorem matrix_r :
    (((r : Model) : GL (Fin D.d) (ZMod 2)) : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) =
      mA D * mB D ^ 3 * mA D * mB D * mA D * mB D ^ 2 :=
  SmallF2PositiveWordBinding.matrix_coe_binding CFSG.Sporadic.Co2.co2Facts.toBaseFacts
    rfl rfl rfl rfl
end SymmetricSubgroupAsymptotics.CoTwoActualWordBinding
