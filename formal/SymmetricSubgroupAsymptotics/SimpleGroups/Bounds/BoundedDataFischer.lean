import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.FischerIndexFloor
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi22NumericalLargeSubgroup
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi23NumericalLargeSubgroup
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi24NumericalLargeSubgroup

/-! The class bounds for the three Fischer groups, from index at least 192. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BoundedDataFischer
open PrimitiveSocleRawStructure PrimitiveNonaffineBudget StrongClassBoundPrimitiveReduction SimpleIndexFloor
attribute [local irreducible] CFSG.Sporadic.Fi22.fi22EquivJ CFSG.Sporadic.Fi24.fi24EquivJ
  CFSG.Monster.B.Fischer.fi22PermEquiv
  Fi22OldNativeFromCentralFields.nativeToOld Fi23OldNativeFromActual.nativeToOld
  FischerTwentyFourPrimeActualOldEquivalence.nativeToOld

theorem budget22 : Budget 192 ((64561751654400 / 192 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

theorem budget23 : Budget 192 ((4089470473293004800 / 192 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

theorem budget24 : Budget 192 ((1255205709190661721292800 / 192 + 1) * 2) := by
  unfold Budget
  exact ⟨fun h => absurd h (by decide), fun _ => by decide +kernel⟩

private theorem not_comm {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : ¬IsMulCommutative G) : ¬IsMulCommutative H := fun hc =>
  hG ⟨⟨fun a b => by
    have h := hc.is_comm.comm (e a) (e b)
    simpa using congrArg e.symm h⟩⟩

private theorem simple_of {G H : Type*} [Group G] [Group H] [IsSimpleGroup G] (e : G ≃* H) : IsSimpleGroup H :=
  e.symm.isSimpleGroup

theorem fi22 [Finite CFSG.Models.Fischer22] [IsSimpleGroup CFSG.Models.Fischer22]
    (hn : ¬IsMulCommutative CFSG.Models.Fischer22) : BoundedData CFSG.Models.Fischer22 := by
  let e : CFSG.Models.Fischer22 ≃* CFSG.Monster.B.Fischer.fi22P :=
    Fi22OldNativeFromCentralFields.nativeToOld.symm.trans CFSG.Monster.B.Fischer.fi22PermEquiv
  have : IsSimpleGroup CFSG.Monster.B.Fischer.fi22P := simple_of e
  have hnon : ¬IsMulCommutative CFSG.Monster.B.Fischer.fi22P := not_comm e hn
  have hout : Nat.card (Outer CFSG.Models.Fischer22) ≤ 2 := by
    rw [@CFSGReduction.outer_card_congr CFSG.Models.Fischer22 CFSG.Monster.B.Fischer.fi22P inferInstance
      inferInstance e]
    exact NumericalAutQuotient.outer_card_le hnon Fi22NumericalLargeSubgroup.aut_card_le
  exact SporadicSectionFloor.boundedData hn 64561751654400 2 192
    ((Nat.card_congr Fi22OldNativeFromCentralFields.nativeToOld.symm.toEquiv).trans CFSG.Sporadic.Fi22.card_Fi22)
    hout (FischerIndexFloor.fi22 Fi22OldNativeFromCentralFields.nativeToOld) (by decide) budget22 (by decide)

theorem fi23 [Finite CFSG.Models.Fischer23] [IsSimpleGroup CFSG.Models.Fischer23]
    (hn : ¬IsMulCommutative CFSG.Models.Fischer23) : BoundedData CFSG.Models.Fischer23 :=
  SporadicSectionFloor.boundedData hn 4089470473293004800 2 192
    ((Nat.card_congr Fi23OldNativeFromActual.nativeToOld.symm.toEquiv).trans CFSG.Sporadic.Fi23.card_Fi23)
    (@ActualSporadicNumericalTransport.outer_card_le_two CFSG.Models.Fischer23 CFSG.Blueprint.NativeSporadic.Fi23
      inferInstance inferInstance Fi23OldNativeFromActual.nativeToOld.symm
      (CFSG.Sporadic.FischerOddCore.card_outer_fi23.le.trans (by decide)))
    (FischerIndexFloor.fi23 Fi23OldNativeFromActual.nativeToOld) (by decide) budget23 (by decide)

theorem fi24 [Finite CFSG.Models.Fischer24Prime] [IsSimpleGroup CFSG.Models.Fischer24Prime]
    (hn : ¬IsMulCommutative CFSG.Models.Fischer24Prime) : BoundedData CFSG.Models.Fischer24Prime := by
  let e : CFSG.Models.Fischer24Prime ≃* CFSG.Sporadic.Fi24.J :=
    FischerTwentyFourPrimeActualOldEquivalence.nativeToOld.symm.trans CFSG.Sporadic.Fi24.fi24EquivJ
  have : IsSimpleGroup CFSG.Sporadic.Fi24.J :=
    @simple_of CFSG.Models.Fischer24Prime CFSG.Sporadic.Fi24.J inferInstance inferInstance inferInstance e
  have hnon : ¬IsMulCommutative CFSG.Sporadic.Fi24.J :=
    @not_comm CFSG.Models.Fischer24Prime CFSG.Sporadic.Fi24.J inferInstance inferInstance e hn
  have hout : Nat.card (Outer CFSG.Models.Fischer24Prime) ≤ 2 := by
    rw [@CFSGReduction.outer_card_congr CFSG.Models.Fischer24Prime CFSG.Sporadic.Fi24.J inferInstance
      inferInstance e]
    exact @NumericalAutQuotient.outer_card_le CFSG.Sporadic.Fi24.J inferInstance inferInstance inferInstance hnon 2
      Fi24NumericalLargeSubgroup.aut_card_le
  exact SporadicSectionFloor.boundedData hn 1255205709190661721292800 2 192
    ((Nat.card_congr e.toEquiv).trans CFSG.Sporadic.Fi24.card_J)
    hout (FischerIndexFloor.fi24 e.symm) (by decide) budget24 (by decide)

end SymmetricSubgroupAsymptotics.BoundedDataFischer
