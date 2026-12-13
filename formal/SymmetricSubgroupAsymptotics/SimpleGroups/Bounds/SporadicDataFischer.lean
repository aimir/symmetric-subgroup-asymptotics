import SymmetricSubgroupAsymptotics.Primitive.PrimitiveBudgetAssembly
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataFischer
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataJankoFour

/-! The class bounds for the Fischer groups and J4. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicDataFischer
open PrimitiveBudgetAssembly

theorem fi22_data : Data (.sporadic .fi22) := @fun hf hs hn => @BoundedDataFischer.fi22 hf hs hn
theorem fi23_data : Data (.sporadic .fi23) := @fun hf hs hn => @BoundedDataFischer.fi23 hf hs hn
theorem fi24Prime_data : Data (.sporadic .fi24Prime) := @fun hf hs hn => @BoundedDataFischer.fi24 hf hs hn
theorem j4_data : Data (.sporadic .j4) := @fun hf hs hn => @BoundedDataJankoFour.j4 hf hs hn

end SymmetricSubgroupAsymptotics.SporadicDataFischer
