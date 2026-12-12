module

public import CFSG.Adapters.TauCetiExceptional.BridgeG2
public import CFSG.LieType.Chevalley.G2ThreeAutomorphismNormalForm
public import CFSG.LieType.Chevalley.AdjointCenter
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms

@[expose] public section

/-! A direct bad-characteristic quantitative packet. The native G2 carrier
is compared only with the genuine upstream root-matrix group, never with the
historical Serre source. The exceptional automorphism, whose square is
Frobenius, gives the exact outer order 2f in characteristic three. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeGTwoThreeOuterOrder
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.Ree CFSG.ComponentClassification.OuterAutomorphisms

variable (K : Type) [Field K] [Finite K] [CharP K 3]

 def outerEquiv (f : ℕ) (hf : 1 ≤ f) (hK : Nat.card K = 3 ^ f) :
    Outer (adjointGroup Tag.G2 K) ≃* Multiplicative (ZMod (2 * f)) := by
  let h := (G2_three_exact_automorphism_normal_form hf K hK).2.2.1
  let Θ := Classical.choose h
  have hsurj := (Classical.choose_spec h).2.1
  have hker := (Classical.choose_spec h).2.2
  have hk : Θ.ker = inner (adjointGroup Tag.G2 K) := hker
  exact (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective Θ hsurj)

 theorem outer_card (f : ℕ) (hf : 1 ≤ f) (hK : Nat.card K = 3 ^ f) :
    Nat.card (Outer (adjointGroup Tag.G2 K)) = 2 * f := by
  rw [Nat.card_congr (outerEquiv K f hf hK).toEquiv]
  change Nat.card (ZMod (2 * f)) = 2 * f
  exact Nat.card_zmod _

/-- The source of this comparison is the actual validated catalogue carrier.
All extra parameters below are ordinary finite-field identities, not model
recognition or desired numerical inequalities. -/
 def actualEquivAdjoint (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid) (hp : q.p ≠ 2)
    (hKq : Nat.card K = q.card) :
    TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩ ≃* adjointGroup Tag.G2 K := by
  let e := (CFSG.TauCetiBridge.untwistedBridge_G2 q hv hp K hKq).some
  exact e.symm.trans ((QuotientGroup.quotientMulEquivOfEq
    (center_adjointGroup_eq_bot (τ := Tag.G2) (K := K))).trans
      (QuotientGroup.quotientBot))

 theorem actual_outer_card (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.G2 q).Valid) (hp : q.p ≠ 2)
    (hKq : Nat.card K = q.card) (f : ℕ) (hf : 1 ≤ f)
    (hK : Nat.card K = 3 ^ f) :
    Nat.card (Outer (TauCeti.ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)) = 2 * f := by
  rw [Nat.card_congr
    (equivalence (actualEquivAdjoint K q hv hp hKq)).toEquiv]
  exact outer_card K f hf hK

end SymmetricSubgroupAsymptotics.TauCetiNativeGTwoThreeOuterOrder
