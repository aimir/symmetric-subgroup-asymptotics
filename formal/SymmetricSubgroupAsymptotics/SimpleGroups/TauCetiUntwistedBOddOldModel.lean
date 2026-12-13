import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TauCetiSpinBOddStatedProjective
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiOddBProjectiveComparison
import SymmetricSubgroupAsymptotics.SimpleGroups.TauCetiUntwistedAOldModel
import SymmetricSubgroupAsymptotics.SimpleGroups.FrobeniusFixedSubfieldGaloisEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBElementaryFieldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBOriginalProjectiveRecognition

/-! Actual validated odd-B classification carrier to the literal old
B-transpose projective Serre group. Each arrow retains its actual field,
basis, root subgroup, and full-centre quotient. No source simplicity or
recognition/order premise is supplied. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUntwistedBOddOldModel
open TauCeti CFSGOrthogonalBSerreMatrices

/-- The actual Frobenius fixed field, with its original defining equation,
is transported to the precise old finite field. -/
def coefficientEquiv (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) :
    ↥(ValidLieTypeIndex.fixedField (⟨.B r q, hv⟩ : ValidLieTypeIndex)) ≃+*
      (TauCetiUntwistedAOldModel.oldPrimePower q).Field := by
  let d : ValidLieTypeIndex := ⟨.B r q, hv⟩
  letI : Fact q.p.Prime := ⟨q.prime_p⟩
  letI : Fact d.characteristic.Prime := ⟨d.1.characteristic_prime⟩
  have e := FrobeniusFixedSubfieldGaloisEquivalence.fieldEquiv
    d.characteristic d.fieldExponent d.fieldExponent_pos d.fixedField
      (fun _ => Iff.rfl)
  change ↥d.fixedField ≃+* GaloisField q.p q.exponent at e
  change ↥d.fixedField ≃+* GaloisField q.p q.exponent
  exact e

def toElementaryProjective (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) (hp : q.p ≠ 2) (hr : 3 ≤ r) :
    ValidLieTypeIndex.Group (⟨.B r q, hv⟩ : ValidLieTypeIndex) ≃*
      elementaryProjective (TauCetiUntwistedAOldModel.oldPrimePower q).Field r := by
  cases r with
  | zero => omega
  | succ n =>
    let d : ValidLieTypeIndex := ⟨.B (n + 1) q, hv⟩
    letI : Fact d.characteristic.Prime := ⟨d.1.characteristic_prime⟩
    have hp' : d.characteristic ≠ 2 := by
      simpa only [d, ValidLieTypeIndex.characteristic, LieTypeIndex.characteristic_B] using hp
    have h2 : (2 : ↥d.fixedField) ≠ 0 :=
      CFSG.ClassicalGroups.Orthogonal.two_ne_zero_of_charP d.characteristic hp'
    exact (TauCetiSpinBOddStatedProjective.typeBGroupEquivStatedProj_odd
      (n + 1) q hv hp hr).trans
        ((TauCetiOddBProjectiveComparison.statedProjEquivNatural
          (↥d.fixedField) n h2 hr).trans
            (CFSGOrthogonalBElementaryFieldEquivalence.projectiveEquiv
              (coefficientEquiv (n + 1) q hv) (n + 1)))

def toOriginalProjective (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) (hp : q.p ≠ 2) (hr : 3 ≤ r) :
    ValidLieTypeIndex.Group (⟨.B r q, hv⟩ : ValidLieTypeIndex) ≃*
      CFSG.Models.Chevalley.Projective (CartanMatrix.B r).transpose
        (TauCetiUntwistedAOldModel.oldPrimePower q).Field := by
  cases r with
  | zero => omega
  | succ n =>
    let d : ValidLieTypeIndex := ⟨.B (n + 1) q, hv⟩
    letI : Fact d.characteristic.Prime := ⟨d.1.characteristic_prime⟩
    have hp' : d.characteristic ≠ 2 := by
      simpa only [d, ValidLieTypeIndex.characteristic, LieTypeIndex.characteristic_B] using hp
    have h2 : (2 : ↥d.fixedField) ≠ 0 :=
      CFSG.ClassicalGroups.Orthogonal.two_ne_zero_of_charP d.characteristic hp'
    have h2old : (2 : (TauCetiUntwistedAOldModel.oldPrimePower q).Field) ≠ 0 := by
      intro he
      apply h2
      apply (coefficientEquiv (n + 1) q hv).injective
      simpa only [map_ofNat, map_zero] using he
    exact (toElementaryProjective (n + 1) q hv hp hr).trans
      (CFSGOrthogonalBOriginalProjectiveRecognition.serreProjectiveEquivElementaryProjective
        (TauCetiUntwistedAOldModel.oldPrimePower q).Field n h2old).symm

end SymmetricSubgroupAsymptotics.TauCetiUntwistedBOddOldModel
