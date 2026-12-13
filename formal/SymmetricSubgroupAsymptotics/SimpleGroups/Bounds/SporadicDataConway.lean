import SymmetricSubgroupAsymptotics.Primitive.PrimitiveBudgetAssembly
import SymmetricSubgroupAsymptotics.SimpleGroups.Bounds.BoundedDataConway

/-! The class bounds for Co1 and Co2. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.SporadicDataConway
open PrimitiveBudgetAssembly

theorem co1_data : Data (.sporadic .co1) := @fun hf hs hn => @BoundedDataConway.one _ _ hf hs hn Co1CheckedRowSeedUnitsEquivalence.nativeToOld
theorem co2_data : Data (.sporadic .co2) := @fun hf hs hn => @BoundedDataConway.two _ _ hf hs hn (@CoTwoOriginalNativeEquivalenceOfSimple.equiv hs).symm

end SymmetricSubgroupAsymptotics.SporadicDataConway
