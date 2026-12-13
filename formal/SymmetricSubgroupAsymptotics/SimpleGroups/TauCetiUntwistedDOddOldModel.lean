import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TauCetiSpinDStatedProjective
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.TauCetiOrthogonalDNaturalOmegaComparison
import SymmetricSubgroupAsymptotics.SimpleGroups.FrobeniusFixedSubfieldGaloisEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDElementaryFieldEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDOriginalProjectiveEquivalence
import SymmetricSubgroupAsymptotics.External.CFSG.Parameters

/-! The actual validated odd-characteristic Spin-D carrier is the literal
historical D projective Serre carrier. Every field, root subgroup, centre,
and original source realization is transported by proved maps. No source
simplicity, desired model recognition, field order or action-table premise
is introduced. The existing exact natural Omega proof is reused unchanged. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiUntwistedDOddOldModel
open TauCeti CFSG.Models.Chevalley

def oldPrimePower (q : TauCeti.PrimePower) : CFSG.PrimePower where
  prime:=q.p
  exponent:=q.exponent
  prime_isPrime:=q.prime_p
  exponent_pos:=q.exponent_pos

def coefficientEquiv (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.D r q).Valid) :
    ↥(ValidLieTypeIndex.fixedField (⟨.D r q,hv⟩ : ValidLieTypeIndex))≃+*
      (oldPrimePower q).Field := by
  let d : ValidLieTypeIndex:=⟨.D r q,hv⟩
  letI : Fact d.characteristic.Prime:=⟨d.characteristic_prime⟩
  letI : Fact q.p.Prime := ⟨q.prime_p⟩
  have h : d.fixedField≃+*GaloisField d.characteristic d.fieldExponent :=
    FrobeniusFixedSubfieldGaloisEquivalence.fieldEquiv d.characteristic d.fieldExponent
      d.fieldExponent_pos d.fixedField (fun x=>by
        rw [d.fixedField_def,TauCeti.mem_frobeniusFixedSubfield])
  change d.fixedField ≃+* GaloisField q.p q.exponent at h
  change d.fixedField ≃+* GaloisField q.p q.exponent
  exact h

theorem two_ne_zero (q : TauCeti.PrimePower) (hp : q.p≠2) :
    (2:(oldPrimePower q).Field)≠0 := by
  letI : Fact q.p.Prime:=⟨q.prime_p⟩
  exact CFSG.ClassicalGroups.Orthogonal.two_ne_zero_of_charP q.p hp

def naturalEquiv (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (LieTypeIndex.D r q).Valid) :
    ValidLieTypeIndex.Group (⟨.D r q,hv⟩ : ValidLieTypeIndex)≃*
      CFSGOrthogonalDSerreMatrices.elementaryProjective (oldPrimePower q).Field r := by
  have hr : 4 ≤ r:=hv.1
  exact (TauCetiSpinDStatedProjective.typeDGroupEquivStatedProj_of_valid r q hv).trans
    ((TauCetiOrthogonalDNaturalOmegaComparison.projectiveEquivStated hr).symm.trans
      (CFSGOrthogonalDElementaryFieldEquivalence.projectiveEquiv (coefficientEquiv r q hv) r))

def equiv (r : ℕ) (q : TauCeti.PrimePower) (hv : (LieTypeIndex.D r q).Valid)
    (hp : q.p≠2) :
    ValidLieTypeIndex.Group (⟨.D r q,hv⟩ : ValidLieTypeIndex)≃*
      Projective (CartanMatrix.D r) (oldPrimePower q).Field := by
  have hr : 4 ≤ r:=hv.1
  have hs : r-4+4=r:=by omega
  have hOld:=CFSGOrthogonalDOriginalProjectiveEquivalence.projectiveEquivElementaryProjective
    (oldPrimePower q).Field (two_ne_zero q hp) (r-4)
  rw [hs] at hOld
  exact (naturalEquiv r q hv).trans hOld.symm

def equivOfEq (d : ValidLieTypeIndex) (r : ℕ) (q : TauCeti.PrimePower)
    (hd : d.val=LieTypeIndex.D r q) (hp : q.p≠2) :
    d.Group≃*Projective (CartanMatrix.D r) (oldPrimePower q).Field := by
  rcases d with ⟨d,hv⟩
  change d=LieTypeIndex.D r q at hd
  subst d
  exact equiv r q hv hp

end SymmetricSubgroupAsymptotics.TauCetiUntwistedDOddOldModel
