import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.TauCetiSpinBSymplecticProjective
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedCOldModel

/-! Actual B2 and characteristic-two B to the natural symplectic quotient.
The imported upstream-only leaf retains the actual spin/Frobenius carriers.
No census, B1/SQTK catalogue theorem, StatedClassical model, old simplicity
or recognition assumption is used. The old-C import is already checked. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUntwistedBSymplecticBridge
open TauCeti

def familyParameter (d : ValidLieTypeIndex) : CFSG.PrimePower where
  prime := d.characteristic
  exponent := d.fieldExponent
  prime_isPrime := d.characteristic_prime
  exponent_pos := d.fieldExponent_pos

theorem canonical_parameter (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) :
    familyParameter (⟨.B r q,hv⟩ : ValidLieTypeIndex) =
      TauCetiUntwistedCOldModel.oldPrimePower q := by
  simp only [familyParameter, TauCetiUntwistedCOldModel.oldPrimePower,
    ValidLieTypeIndex.characteristic, LieTypeIndex.characteristic_B,
    ValidLieTypeIndex.fieldExponent, LieTypeIndex.fieldExponent_B]

def coefficientEquiv (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid) :
    ↥(ValidLieTypeIndex.fixedField (⟨.B r q,hv⟩ : ValidLieTypeIndex)) ≃+*
      (TauCetiUntwistedCOldModel.oldPrimePower q).Field := by
  have e : ↥(ValidLieTypeIndex.fixedField (⟨.B r q,hv⟩ : ValidLieTypeIndex)) ≃+*
      (familyParameter (⟨.B r q,hv⟩ : ValidLieTypeIndex)).Field :=
    TauCetiSpinBSymplecticProjective.fixedFieldEquiv (⟨.B r q,hv⟩ : ValidLieTypeIndex)
  have hp := canonical_parameter r q hv
  rw [hp] at e
  exact e

def rankTwoEquiv (q : PrimePower) (hv : (LieTypeIndex.B 2 q).Valid) :
    ValidLieTypeIndex.Group (⟨.B 2 q,hv⟩ : ValidLieTypeIndex) ≃*
      CFSGSymplecticSerreMatrices.elementaryProjective
        (TauCetiUntwistedCOldModel.oldPrimePower q).Field 2 :=
  (TauCetiSpinBSymplecticProjective.typeB2EquivClassicalProjective q hv).trans
    ((CFSGCenterQuotientEquiv.equiv
      (TauCetiSymplecticFixedCandidate.fieldEquiv 2 (coefficientEquiv 2 q hv))).trans
        (TauCetiSymplecticElementaryBridge.projectiveClassicalEquivElementary 2 _))

def characteristicTwoEquiv (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid)
    (hp : q.p = 2) (hr : 3 ≤ r) :
    ValidLieTypeIndex.Group (⟨.B r q,hv⟩ : ValidLieTypeIndex) ≃*
      CFSGSymplecticSerreMatrices.elementaryProjective
        (TauCetiUntwistedCOldModel.oldPrimePower q).Field r :=
  (TauCetiSpinBSymplecticProjective.typeBEvenEquivClassicalProjective r q hv hp hr).trans
    ((CFSGCenterQuotientEquiv.equiv
      (TauCetiSymplecticFixedCandidate.fieldEquiv r (coefficientEquiv r q hv))).trans
        (TauCetiSymplecticElementaryBridge.projectiveClassicalEquivElementary r _))

end SymmetricSubgroupAsymptotics.TauCetiUntwistedBSymplecticBridge
