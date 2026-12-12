module

public import SymmetricSubgroupAsymptotics.GeneratedCarrier16T1086.QuotientData

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem quotientNextChecked007 : ∀ i : Fin 256,
    (224 : ℕ) ≤ i.val → i.val < 256 → ∀ j : Fin 4, quotientElement ((quotientNextTable i)[j.val]!) = quotientElement i * quotientGenerators j := by decide +kernel

theorem quotientWordsChecked007 : ∀ i : Fin 256,
    (224 : ℕ) ≤ i.val → i.val < 256 → quotientElement i = ((quotientWordTable i).map quotientGenerators).prod := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086
