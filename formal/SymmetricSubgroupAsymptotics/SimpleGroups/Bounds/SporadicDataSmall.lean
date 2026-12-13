import SymmetricSubgroupAsymptotics.Primitive.PrimitiveBudgetAssembly
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataHeld
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataHigmanSims
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataJankoOne
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataJankoThree
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataJankoTwo
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataMathieuLarge
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataRudvalis
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataSuzuki
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataTits

/-! The class bounds for the Tits group and ten sporadic groups. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicDataSmall
open PrimitiveBudgetAssembly

theorem tits_data : Data .tits := @fun hf hs hn => @BoundedDataTits.tits hf hs hn
theorem m22_data : Data (.sporadic .m22) := @fun hf hs hn => @BoundedDataMathieuLarge.m22 hf
theorem m23_data : Data (.sporadic .m23) := @fun hf hs hn => @BoundedDataMathieuLarge.m23 hf
theorem m24_data : Data (.sporadic .m24) := @fun hf hs hn => @BoundedDataMathieuLarge.m24 hf
theorem j1_data : Data (.sporadic .j1) := @fun hf hs hn => @BoundedDataJankoOne.j1 hf hs hn
theorem j2_data : Data (.sporadic .j2) := @fun hf hs hn => @BoundedDataJankoTwo.j2 hf hs hn
theorem j3_data : Data (.sporadic .j3) := @fun hf hs hn => @BoundedDataJankoThree.j3 hf hs hn
theorem hs_data : Data (.sporadic .hs) := @fun hf hs hn => @BoundedDataHigmanSims.hs hf hs hn
theorem he_data : Data (.sporadic .he) := @fun hf hs hn => @BoundedDataHeld.he hf hs hn
theorem ru_data : Data (.sporadic .ru) := @fun hf hs hn => @BoundedDataRudvalis.ru hf hs hn
theorem suz_data : Data (.sporadic .suz) := @fun hf hs hn => @BoundedDataSuzuki.suz hf hs hn

end SymmetricSubgroupAsymptotics.SporadicDataSmall
