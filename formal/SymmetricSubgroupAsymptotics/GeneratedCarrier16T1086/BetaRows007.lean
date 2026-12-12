module

public import SymmetricSubgroupAsymptotics.GeneratedCarrier16T1086.BetaData

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

theorem betaNextChecked007 : ∀ i : Fin 256,
    (224 : ℕ) ≤ i.val → i.val < 256 → ∀ j : Fin 4, (betaSource ((betaNextTable i)[j.val]!), betaTarget ((betaNextTable i)[j.val]!)) = (betaSource i, betaTarget i) * (fun j => (betaGenerators j, betaImages j)) j := by decide +kernel

theorem betaWordsChecked007 : ∀ i : Fin 256,
    (224 : ℕ) ≤ i.val → i.val < 256 → (betaSource i, betaTarget i) = ((betaWordTable i).map (fun j => (betaGenerators j, betaImages j))).prod := by decide +kernel

theorem betaFirstKernelChecked007 : ∀ i : Fin 256,
    (224 : ℕ) ≤ i.val → i.val < 256 → betaSource i = 1 → betaTarget i = 1 := by decide +kernel


end SymmetricSubgroupAsymptotics.BinaryChart16T1086
