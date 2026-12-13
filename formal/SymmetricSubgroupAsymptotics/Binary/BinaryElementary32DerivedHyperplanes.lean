import SymmetricSubgroupAsymptotics.Binary.BinaryElementary32DerivedHyperplaneCode1To23
import SymmetricSubgroupAsymptotics.Binary.BinaryElementary32DerivedHyperplaneCode24To31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplanes
open BinaryElementary32FiniteCapacity
theorem capacity_le : ∀ c : Fin 32,c≠0 →
    capacity (binaryFiveHyperplane BinaryElementaryPhiZeroIntrinsicRadical.radical c)≤512 := by
  intro c hc
  fin_cases c
  · exact (hc rfl).elim
  · exact BinaryElementary32DerivedHyperplaneCode1.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode2.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode3.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode4.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode5.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode6.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode7.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode8.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode9.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode10.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode11.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode12.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode13.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode14.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode15.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode16.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode17.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode18.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode19.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode20.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode21.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode22.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode23.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode24.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode25.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode26.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode27.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode28.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode29.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode30.capacity_le
  · exact BinaryElementary32DerivedHyperplaneCode31.capacity_le
end SymmetricSubgroupAsymptotics.BinaryElementary32DerivedHyperplanes
