module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDDerivedNegativePairedRoots
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDMatrixWeylParity
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGMatrixPairRotationMonomial
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGMonomialProductCoordinates
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDFixedChainLift
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDGenerationMonomialAction

@[expose] public section

/-! A retained chain root, conjugated by the actual paired Weyl word,
gives the terminal fork root of the smaller split-D block. Both signs
and all fixed-field parameters are retained in the same original
Derived preimage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGTwistedDRetainedForkRoots
open CFSGOrthogonalDSerreMatrices CFSGOrthogonalDGenerationForkTorus
open CFSGTwistedDFixedChainLift
open CFSGTwistedDA2MatrixWitness CFSGOrthogonalDGenerationSLDouble
open CFSGTwistedDDerivedPairedRoots CFSGTwistedA2FixedField

theorem chain_val (K : Type) [Field K] (r : ℕ) (i j : Fin r)
    (hij : i ≠ j) (a : K) :
    ((chain K r i j hij a).val : Mat K r) =
      1 + Matrix.single (Sum.inl i) (Sum.inl j) a -
        Matrix.single (Sum.inr j) (Sum.inr i) a := by
  change (doubleHom K r (CFSGTypeAElementaryMatrices.elementary hij a) : Mat K r) = _
  rw [doubleHom_elementary_val]
  simp only [chainMatrix, smul_sub, Matrix.smul_single, smul_eq_mul, mul_one]
  abel

theorem chain_mem (s : ℕ) (q : CFSG.PrimePower) (i j : Fin (s + 3))
    (hij : i ≠ j) (a : fixedField q) :
    chain (q.Extension 2) (s + 4) i.castSucc j.castSucc
      ((Fin.castSucc_injective (s + 3)).ne hij) (a : q.Extension 2) ∈
      naturalDerivedPreimage s q := by
  rw [← fixedChainLift_elementary s q i j hij a]
  exact fixedChainLift_mem s q _

end SymmetricSubgroupAsymptotics.CFSGTwistedDRetainedForkRoots
