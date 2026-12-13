module

public import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Inj
public import CFSG.Adapters.TauCetiExceptional.BigCellG2Three
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGEvenFiniteFieldFrobeniusNarrowE
public import CFSG.Adapters.TauCetiExceptional.EvenDegree
public import CFSG.Adapters.TauCetiExceptional.EvenConj
public import CFSG.Adapters.TauCetiExceptional.BigCellEndgameE
public import CFSG.Adapters.TauCetiExceptional.EvenTail
public import CFSG.LieType.Chevalley.G2ThreeAutomorphismNormalForm
public import CFSG.LieType.Chevalley.IntrinsicSimplePairs
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Tits.MsideParabolicEscape.F4AdjointCert
public import CFSG.LieType.Ree.Duality
public import CFSG.LieType.Chevalley.EvenF4SimplePairs
public import CFSG.LieType.Chevalley.RootDiagonalTorusWords
public import CFSG.LieType.Chevalley.RootCommutatorPairTable
public import CFSG.LieType.Chevalley.EvenF4AutomorphismNormalForm
public import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Endgame
public import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Equiv
public import CFSG.LieType.Ree.Endo
public import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Model
public import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Index
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.AmbientGroup

public noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiNativeReeFFourClassifiedFiniteDescent
open CFSG.TauCetiBridge CFSG.Blueprint TauCeti

theorem nonempty_candidate_equiv_of_card
    {L : Type} [Field L] [Algebra (ZMod 2) L] [IsAlgClosed L] (hZ : ReeF4.ZerosInAdjoint L)
    {m : ℕ} {S : F4ShortRoot.PrimeField.points L →* F4ShortRoot.PrimeField.points L}
    (hS : ReeF4.IsReeSteinberg m S)
    (hSS : ∀ g, S (S g) = F4ShortRoot.PrimeField.frobenius (2 * m + 1) L g)
    {K : Type} [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    Nonempty (FixedPointCandidate S ≃* FixedPointCandidate (ReeF4.reeF K m)) := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  obtain ⟨φ⟩ : Nonempty (K →ₐ[ZMod 2] L) := ⟨IsAlgClosed.lift⟩
  let _ : Algebra K L := φ.toRingHom.toAlgebra
  exact ReeF4.nonempty_candidate_equiv hZ hS hSS hK

theorem reeF4_candidate_equiv_of_card
    (d : ReeF4LieIndex) {K : Type} [Field K] [Finite K] [CharP K 2]
    (hK : Nat.card K = 2 ^ (2 * d.toSuzukiReeIndex.halfExponent + 1)) :
    Nonempty (FixedPointCandidate d.steinberg ≃*
      FixedPointCandidate (ReeF4.reeF K d.toSuzukiReeIndex.halfExponent)) := by
  have hSS : ∀ g, d.steinberg (d.steinberg g) = F4ShortRoot.PrimeField.frobenius
      (2 * d.toSuzukiReeIndex.halfExponent + 1) d.1.Closure g := fun g => by
    rw [d.steinberg_steinberg, ReeF4LieIndex.frobenius_def,
      d.toSuzukiReeIndex.fieldExponent_eq_two_mul_halfExponent_add_one]
  exact nonempty_candidate_equiv_of_card (ReeF4.zerosInAdjoint_reeF4 d)
    (ReeF4.isReeSteinberg_reeF4 d) hSS hK

theorem tits_candidate_equiv_of_card
    (d : TitsLieIndex) {K : Type} [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 2) :
    Nonempty (FixedPointCandidate d.steinberg ≃* FixedPointCandidate (ReeF4.reeF K 0)) := by
  have hSS : ∀ g, d.steinberg (d.steinberg g) =
      F4ShortRoot.PrimeField.frobenius (2 * 0 + 1) d.1.Closure g := fun g => by
    rw [d.steinberg_steinberg, TitsLieIndex.frobenius_def]
  exact nonempty_candidate_equiv_of_card (ReeF4.zerosInAdjoint_tits d)
    (ReeF4.isReeSteinberg_tits d) hSS hK

theorem reeActualCandidateEquiv (m : ℕ) (hv : (LieTypeIndex.reeF4 m).Valid)
    (K : Type) [Field K] [Finite K] [CharP K 2]
    (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    Nonempty (ValidLieTypeIndex.Group (⟨.reeF4 m,hv⟩ : ValidLieTypeIndex) ≃*
      FixedPointCandidate (ReeF4.reeF K m)) := by
  have hh : (ReeF4LieIndex.of m hv).toSuzukiReeIndex.halfExponent = m :=
    SuzukiReeIndex.halfExponent_reeF4 m hv
  have hcard : Nat.card K =
      2 ^ (2 * (ReeF4LieIndex.of m hv).toSuzukiReeIndex.halfExponent + 1) := by
    rw [hh]
    exact hK
  change Nonempty (FixedPointCandidate (ReeF4LieIndex.of m hv).steinberg ≃*
    FixedPointCandidate (ReeF4.reeF K m))
  have h := reeF4_candidate_equiv_of_card (ReeF4LieIndex.of m hv) hcard
  rw [hh] at h
  exact h

theorem titsActualCandidateEquiv (hv : LieTypeIndex.tits.Valid)
    (K : Type) [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 2) :
    Nonempty (ValidLieTypeIndex.Group (⟨.tits,hv⟩ : ValidLieTypeIndex) ≃*
      FixedPointCandidate (ReeF4.reeF K 0)) :=
  tits_candidate_equiv_of_card TitsLieIndex.of hK

end SymmetricSubgroupAsymptotics.TauCetiNativeReeFFourClassifiedFiniteDescent
