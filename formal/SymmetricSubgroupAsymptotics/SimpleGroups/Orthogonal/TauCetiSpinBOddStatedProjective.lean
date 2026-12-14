/-
Selected proof extraction from AxiomMath/CFSG, commit
69cb972f587a3ecc035e092253167ff2e303c962:
CFSG/RankThree/PartTwo/Census/Carrier/SpinBOdd.lean.
Released under Apache 2.0; see upstream LICENSE.
The odd-characteristic fixed-field and actual B equivalence proof bodies
are retained. SpinBBridge and later catalogue corollaries are omitted.
The generic derived-central-quotient argument is the isolated D proof.
-/
module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TauCetiDerivedCentralKernelComparison
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinBOrth
public import TauCeti.Algebra.Lie.Orthogonal.TypeB.SpinCarrier.FixedPoints
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.GraphTwisted
import all TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Basic
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius
import all TauCeti.Algebra.CharP.Frobenius.Fixed

public noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiSpinBOddStatedProjective

open TauCeti CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Spin
open CFSG.RankThree.PartTwo.Census.Carrier.SpinB
open SymmetricSubgroupAsymptotics.TauCetiDerivedCentralKernelComparison (dcqEquivOfCentralKernel)

theorem two_ne_zero_frobeniusFixedSubfield {A : Type} [Field A] {p : ℕ} [Fact p.Prime]
    [CharP A p] (hp : p ≠ 2) (k : ℕ) : (2 : ↥(frobeniusFixedSubfield A p k)) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ↥(frobeniusFixedSubfield A p k)) = 0 := by rwa [Nat.cast_ofNat]
  rw [CharP.cast_eq_zero_iff _ p] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

def typeBGroupEquivStatedProj_odd (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid)
    (hp : q.p ≠ 2) (hr : 3 ≤ r) :
    ValidLieTypeIndex.Group ⟨.B r q, hv⟩ ≃*
      StatedProj (StatedOmega
        (StatedQuadOdd r ↥(ValidLieTypeIndex.fixedField ⟨.B r q, hv⟩))) := by
  cases r with
  | zero => exact absurd hr (by omega)
  | succ m =>
    have h2 := two_ne_zero_frobeniusFixedSubfield
      (A := ValidLieTypeIndex.Closure ⟨.B (m + 1) q, hv⟩)
      (fun h => hp ((show ValidLieTypeIndex.characteristic ⟨.B (m + 1) q, hv⟩ = q.p from
        LieTypeIndex.characteristic_B (m + 1) q).symm.trans h))
      (ValidLieTypeIndex.fieldExponent ⟨.B (m + 1) q, hv⟩)
    have hperf := isPerfect_statedOmega_quadOdd (n := m + 1) h2 hr
    have hperf' : ⁅StatedOmega (StatedQuadOdd (m + 1) ↥(frobeniusFixedSubfield
          (ValidLieTypeIndex.Closure ⟨.B (m + 1) q, hv⟩)
          (ValidLieTypeIndex.characteristic ⟨.B (m + 1) q, hv⟩)
          (ValidLieTypeIndex.fieldExponent ⟨.B (m + 1) q, hv⟩))),
        StatedOmega (StatedQuadOdd (m + 1) ↥(frobeniusFixedSubfield
          (ValidLieTypeIndex.Closure ⟨.B (m + 1) q, hv⟩)
          (ValidLieTypeIndex.characteristic ⟨.B (m + 1) q, hv⟩)
          (ValidLieTypeIndex.fieldExponent ⟨.B (m + 1) q, hv⟩)))⁆ =
        StatedOmega (StatedQuadOdd (m + 1) ↥(frobeniusFixedSubfield
          (ValidLieTypeIndex.Closure ⟨.B (m + 1) q, hv⟩)
          (ValidLieTypeIndex.characteristic ⟨.B (m + 1) q, hv⟩)
          (ValidLieTypeIndex.fieldExponent ⟨.B (m + 1) q, hv⟩))) := by
      rw [← Subgroup.map_subtype_commutator, hperf.commutator_eq_top, Subgroup.map_top,
        Subgroup.range_subtype]
    let e1 : ValidLieTypeIndex.Group ⟨.B (m + 1) q, hv⟩ ≃* DerivedCentralQuotient
        ↥(TypeBSpinCarrier.points m ↥(frobeniusFixedSubring
          (ValidLieTypeIndex.Closure ⟨.B (m + 1) q, hv⟩)
          (ValidLieTypeIndex.characteristic ⟨.B (m + 1) q, hv⟩)
          (ValidLieTypeIndex.fieldExponent ⟨.B (m + 1) q, hv⟩))) :=
      DerivedCentralQuotient.congr (TypeBSpinCarrier.pointsMulEquivFixedSubgroupFrobenius m
        (ValidLieTypeIndex.characteristic ⟨.B (m + 1) q, hv⟩)
        (ValidLieTypeIndex.fieldExponent ⟨.B (m + 1) q, hv⟩)
        (ValidLieTypeIndex.Closure ⟨.B (m + 1) q, hv⟩)).symm
    let e2 := dcqEquivOfCentralKernel (orthPointsB m _) (orthPointsB_ker_le_center m)
      (commutator_rangeB m h2 (by omega)) hperf'
    let e3 := QuotientGroup.quotientMulEquivOfEq (center_statedOmega_quadOdd (K := ↥(
      frobeniusFixedSubfield (ValidLieTypeIndex.Closure ⟨.B (m + 1) q, hv⟩)
        (ValidLieTypeIndex.characteristic ⟨.B (m + 1) q, hv⟩)
        (ValidLieTypeIndex.fieldExponent ⟨.B (m + 1) q, hv⟩))) (n := m + 1) h2 hr)
    exact e1.trans (e2.trans e3)

end SymmetricSubgroupAsymptotics.TauCetiSpinBOddStatedProjective
