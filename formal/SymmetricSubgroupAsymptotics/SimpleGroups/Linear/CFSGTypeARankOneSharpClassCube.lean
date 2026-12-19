import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.SLTwoSharpConjugacyClassBound
import SymmetricSubgroupAsymptotics.SimpleGroups.Linear.CFSGTypeARankOneSharpComponentOrderCube
import Mathlib.Data.Nat.Prime.Basic

/-! The same literal SL2-to-original-PSL2 quotient transfers the sharper
trace count. Actual field exponents suffice to pay every component class
cube from field order seventeen onward. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGTypeARankOneSharpClassCube
open PrimitiveSocleRawStructure CFSGPSLTwoRootCoordinates

theorem typeA_rank_one_class_card_le (q : CFSG.PrimePower) :
    Nat.card (ConjClasses (CFSG.Models.A 1 q)) ≤ q.order+4 := by
  have h := Nat.card_le_card_of_surjective (ConjClasses.map (projection (F:=q.Field)))
    (ConjClasses.map_surjective (projection_surjective (F:=q.Field)))
  exact h.trans (by simpa only [q.card_field] using! SLTwoSharpConjugacyClassBound.class_card_le q.Field)

end SymmetricSubgroupAsymptotics.CFSGTypeARankOneSharpClassCube
