import SymmetricSubgroupAsymptotics.Primitive.PrimitiveBudgetAssembly
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataConwayThree
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataHaradaNorton
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataLyons
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataMcLaughlin
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataONan

/-! The class bounds for McL, O'N, Ly, HN and Co3. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicDataMiddle
open PrimitiveBudgetAssembly

theorem mcl_data : Data (.sporadic .mcl) := @fun hf hs hn => @BoundedDataMcLaughlin.mcl hf hs hn
theorem onan_data : Data (.sporadic .onan) := @fun hf hs hn => @BoundedDataONan.onan hf hs hn
theorem ly_data : Data (.sporadic .ly) := @fun hf hs hn => @BoundedDataLyons.ly hf hs hn
theorem hn_data : Data (.sporadic .hn) := @fun hf hs hn => @BoundedDataHaradaNorton.hn hf hs hn
theorem co3_data : Data (.sporadic .co3) := @fun hf hs hn => @BoundedDataConwayThree.co3 hf hs hn

end SymmetricSubgroupAsymptotics.SporadicDataMiddle
