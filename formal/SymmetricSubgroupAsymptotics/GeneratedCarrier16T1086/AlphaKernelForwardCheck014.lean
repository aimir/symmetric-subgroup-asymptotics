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

theorem alphaKernelForwardChecked014 : ∀ i : Fin 1024,
    (448 : ℕ) ≤ i.val → i.val < 480 → alphaTarget i = 1 → alphaSource i = axisElement (alphaKernelForward i) := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086
