module

public import SymmetricSubgroupAsymptotics.GeneratedCarrier16T1086.AlphaMapsData

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem alphaRangeBackwardChecked004 : ∀ i : Fin 256,
    (128 : ℕ) ≤ i.val → i.val < 160 → quotientElement i = alphaTarget (alphaRangeBackward i) := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086
