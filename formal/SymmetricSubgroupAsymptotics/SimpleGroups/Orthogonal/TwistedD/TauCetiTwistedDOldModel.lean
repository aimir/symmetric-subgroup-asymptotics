import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDOriginalProjectiveFixed
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDProjectiveFixedFieldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDProjectiveFixedOmegaOdd
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDProjectiveFixedOmegaTwo
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDSameOmegaFieldNormalization
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.CFSGStatedMinusOmegaFieldTransport
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedAOldModel
import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDOdd

/-! Constructor-retaining actual twisted-D ↔ historical original Serre model.
The SAME actual closure root omega is pulled into its quadratic fixed field;
all field/coefficients and projective-fixed derived quotients are transported
by the explicit preceding proofs. No source simplicity, recognition callback,
strict-fixed lifting premise, or historical perfectness is an input. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiTwistedDOldModel
open TauCeti CFSG.RankThree.PartTwo.Census.Carrier.SpinD
open CFSG.Assembly.LowTwoRank
open CFSG.RankThree.PartTwo.Census.Carrier.SpinFrame
open CFSGOrthogonalDSameOmegaFieldNormalization CFSGOrthogonalDNaturalStrictKernel
open CFSGProjectiveFixedQuotient
variable (q : CFSG.PrimePower) (L : Type) [Field L] [IsAlgClosed L] [CharP L q.prime]

instance base_finite : Finite (baseField q L) := by
  let e := FrobeniusFixedSubfieldGaloisEquivalence.fieldEquiv q.prime q.exponent
    q.exponent_pos (baseField q L) (fun _ => Iff.rfl)
  exact Finite.of_injective e e.injective

instance nested_finite : Finite (nestedBase q L) :=
  Finite.of_injective (nestedBaseEquiv q L) (nestedBaseEquiv q L).injective

variable (s : ℕ) (omega : L)
    (hne : omega ≠ iterateFrobenius L q.prime q.exponent omega)
    (hcycle : iterateFrobenius L q.prime q.exponent
      (iterateFrobenius L q.prime q.exponent omega) = omega)

include hne in
private theorem quadratic_omega_ne : omegaQuadratic q L omega hcycle ≠
    quadraticFrobenius q L (omegaQuadratic q L omega hcycle) := by
  intro h
  exact hne (congrArg (fun x : quadraticField q L => (x : L)) h)

/-- Dependent equality transport retains the quotient's canonical group law. -/
private def statedProjectiveCoeffEquiv {K : Type} [Field K] (n : ℕ)
    (b c b' c' : K) (hb : b = b') (hc : c = c') :
    StatedProj (StatedOmega (StatedQuadMinus n K b c)) ≃*
      StatedProj (StatedOmega (StatedQuadMinus n K b' c')) := by
  subst b'
  subst c'
  exact MulEquiv.refl _

/-- Exact historical model to the SAME stated quadratic target used by the
actual upstream SpinTDOdd descent. All characteristic branches are discharged. -/
def oldEquivSameStated : CFSG.Models.TwistedD (s+4) q ≃*
    StatedProj (StatedOmega (StatedQuadMinus (s+4) (baseField q L)
      (coefB (iterateFrobenius L q.prime q.exponent) (baseField q L) (fun _ => Iff.rfl) hcycle)
      (coefC (iterateFrobenius L q.prime q.exponent) (baseField q L) (fun _ => Iff.rfl) hcycle))) := by
  let e := quadraticEquivOld q L
  let t := quadraticFrobenius q L
  let w := omegaQuadratic q L omega hcycle
  have hw : w ≠ t w := quadratic_omega_ne q L omega hne hcycle
  have hww : t (t w) = w := omegaQuadratic_cycle q L omega hcycle
  let eField := CFSGOrthogonalDProjectiveFixedFieldEquivalence.derivedCentralEquiv s e t
    (CFSGSerreOrdinaryTwists.definingFieldAutomorphism q 2) (quadraticEquivOld_frobenius q L)
  let eOld := (CFSGOrthogonalDOriginalProjectiveFixed.oldTwistedDEquivProjectiveFixed s q).trans eField.symm
  have eOmega : CFSGSerreFixedModelEquivalence.DerivedCentralQuotient
      (fixedClasses (elementaryAut (quadraticField q L) s t)) ≃*
      StatedProj (StatedOmega (StatedQuadMinus (s+4) (nestedBase q L)
        (coefB t.toRingHom (nestedBase q L) (nested_fixed q L) hww)
        (coefC t.toRingHom (nestedBase q L) (nested_fixed q L) hww))) := by
    by_cases hp : q.prime = 2
    · letI : CharP (quadraticField q L) 2 := by rw [← hp]; infer_instance
      exact CFSGOrthogonalDProjectiveFixedOmegaTwo.projectiveFixedDerivedCentralEquiv
        (quadraticField q L) s t (nestedBase q L) (nested_fixed q L) w hw hww
    · have hodd : ringChar (nestedBase q L) ≠ 2 := by
        rw [ringChar.eq (nestedBase q L) q.prime]
        exact hp
      exact CFSGOrthogonalDProjectiveFixedOmegaOdd.projectiveFixedDerivedCentralEquiv
        (quadraticField q L) s t (nestedBase q L) (nested_fixed q L) w hw hww hodd
  let eCoef := CFSGStatedMinusOmegaFieldTransport.projectiveOmegaEquiv (nestedBaseEquiv q L)
    (s+4) (by omega) (coefB t.toRingHom (nestedBase q L) (nested_fixed q L) hww)
    (coefC t.toRingHom (nestedBase q L) (nested_fixed q L) hww)
    (coef_irreducible t.toRingHom (nestedBase q L) (nested_fixed q L) hww hw)
  have eCoef' : StatedProj (StatedOmega (StatedQuadMinus (s+4) (nestedBase q L)
        (coefB t.toRingHom (nestedBase q L) (nested_fixed q L) hww)
        (coefC t.toRingHom (nestedBase q L) (nested_fixed q L) hww))) ≃*
      StatedProj (StatedOmega (StatedQuadMinus (s+4) (baseField q L)
        (coefB (iterateFrobenius L q.prime q.exponent) (baseField q L) (fun _ => Iff.rfl) hcycle)
        (coefC (iterateFrobenius L q.prime q.exponent) (baseField q L) (fun _ => Iff.rfl) hcycle))) := by
    exact eCoef.trans (statedProjectiveCoeffEquiv (s+4) _ _ _ _
      (same_coefB q L omega hcycle) (same_coefC q L omega hcycle))
  exact eOld.trans (eOmega.trans eCoef')

set_option maxHeartbeats 2000000 in
/-- Actual valid constructor, all ranks and all finite fields. The root
witness is chosen from the proved upstream quadratic-existence theorem. -/
def classifiedEquivOldOffset (s : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.twistedD (s+4) q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.twistedD (s+4) q,hv⟩ : ValidLieTypeIndex) ≃*
      CFSG.Models.TwistedD (s+4) (TauCetiUntwistedAOldModel.oldPrimePower q) := by
  exact Classical.choice (by
    let qo := TauCetiUntwistedAOldModel.oldPrimePower q
    let d : ValidLieTypeIndex := ⟨LieTypeIndex.twistedD (s+4) q,hv⟩
    let L := ValidLieTypeIndex.Closure d
    letI : CharP L q.p :=
      inferInstanceAs (CharP (ValidLieTypeIndex.Closure d) d.characteristic)
    letI : ExpChar L q.p := ExpChar.prime q.prime_p
    let S := baseField qo L
    have hS : ∀ x : L, x ∈ S ↔ iterateFrobenius L q.p q.exponent x = x := fun _ => Iff.rfl
    obtain ⟨omega,hne,hcycle⟩ := exists_twist_root (iterateFrobenius L q.p q.exponent) S hS
    exact ⟨(dcqEquivTwistedFixed (by omega : 4 ≤ (s+3)+1) q.p q.exponent S hS hne hcycle).trans
      (oldEquivSameStated qo L s omega hne hcycle).symm⟩)

def classifiedEquivOld (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.twistedD r q).Valid) :
    ValidLieTypeIndex.Group (⟨LieTypeIndex.twistedD r q,hv⟩ : ValidLieTypeIndex) ≃*
      CFSG.Models.TwistedD r (TauCetiUntwistedAOldModel.oldPrimePower q) := by
  exact Classical.choice (by
    have hr : 4 ≤ r := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
    obtain ⟨s,rfl⟩ : ∃ s, r=s+4 := ⟨r-4,by omega⟩
    exact ⟨classifiedEquivOldOffset s q hv⟩)

def classifiedEquivOfEq (d : ValidLieTypeIndex) (r : ℕ) (q : TauCeti.PrimePower)
    (hd : d.val=LieTypeIndex.twistedD r q) :
    ValidLieTypeIndex.Group d ≃* CFSG.Models.TwistedD r (TauCetiUntwistedAOldModel.oldPrimePower q) := by
  rcases d with ⟨d,hv⟩
  change d=LieTypeIndex.twistedD r q at hd
  subst d
  exact classifiedEquivOld r q hv

end SymmetricSubgroupAsymptotics.TauCetiTwistedDOldModel
