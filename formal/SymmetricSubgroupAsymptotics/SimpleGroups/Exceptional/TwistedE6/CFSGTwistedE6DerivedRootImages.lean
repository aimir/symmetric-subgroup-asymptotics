module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.TwistedE6.CFSGTwistedE6FixedA2
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoGeckAdjacentWeylConjugacy
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoGeckOrthogonalColumns
public import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSerreQuadraticCanonicalTransport
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreQuadraticCanonicalRootAdditive

@[expose] public section

/-! Explicit actual commutators in the DERIVED pinned fixed subgroup.
When 2 is nonzero their original E6 image is the fixed long root at 1.
Characteristic two is intentionally not covered by this calculation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
open scoped commutatorElement
namespace SymmetricSubgroupAsymptotics.CFSGTwistedE6FixedA2
open CFSG.Models.Chevalley CFSGSerreQuadraticMatrix CFSGExceptionalGeckIntegralData
open CFSGExceptionalNormTwoBases CFSGNormTwoRootPairing CFSGExceptionalCartanPositiveDefinite
open CFSGSerreOrdinaryTwists
local instance twistedE6DerivedRootImagesDecEq : DecidableEq (Roots CartanMatrix.E₆) := Classical.decEq _

def halfParameter (q : CFSG.PrimePower) : q.Extension 2 := -(2:q.Extension 2)⁻¹

theorem halfParameter_fixed (q : CFSG.PrimePower) :
    definingFieldAutomorphism q 2 (halfParameter q)=halfParameter q := by
  simp only [halfParameter,map_neg,map_inv₀,map_ofNat]

def derivedRootLift (q : CFSG.PrimePower) (neg : Bool) : Derived q :=
  CFSGSerreFixedRootElements.derivedCommutator CartanMatrix.E₆ (q.Extension 2)
    CFSG.Models.e6Twist (fun _=>q.order) ((weyl q 0)^2)
    (root q neg 1 (halfParameter q) (halfParameter_fixed q))

def derivedImageAction (q : CFSG.PrimePower) :=
  (imageRepresentation E6Data (q.Extension 2)).comp (derivedToOriginal q)

private theorem adjacent_pairing :
    CFSGIntegerMatrixPairing.integerPairing CartanMatrix.E₆
      (E6Index 1:Roots CartanMatrix.E₆).val (E6Index 3:Roots CartanMatrix.E₆).val= -1 := by
  rw [CFSGNormTwoGeckOrthogonalColumns.integerPairing_eq_cartan]
  have hh := congrFun (congrFun E6_cartan 3) 1
  change E6Base.cartanMatrix (E6Index 1) (E6Index 3)=CartanMatrix.E₆ 3 1 at hh
  exact hh.trans (by decide)

private theorem adjacent_rational_sign (neg : Bool) :
    (canonicalWeyl E6Data ℚ 1 : Matrix (E6Base.support⊕Roots CartanMatrix.E₆)
      (E6Base.support⊕Roots CartanMatrix.E₆) ℚ)^2*fieldRoot E6Data ℚ neg 3=
    -(fieldRoot E6Data ℚ neg 3*(canonicalWeyl E6Data ℚ 1 : Matrix
      (E6Base.support⊕Roots CartanMatrix.E₆) (E6Base.support⊕Roots CartanMatrix.E₆) ℚ)^2) := by
  simpa only [E6Data,canonicalWeyl_transportSource,fieldRoot_transportSource] using!
    CFSGNormTwoGeckAdjacentWeylConjugacy.rational_adjacent_sign CartanMatrix.E₆
      CartanMatrix.E₆_transpose E6_positive_definite E6Base E6Index 1 3 adjacent_pairing neg

end SymmetricSubgroupAsymptotics.CFSGTwistedE6FixedA2
