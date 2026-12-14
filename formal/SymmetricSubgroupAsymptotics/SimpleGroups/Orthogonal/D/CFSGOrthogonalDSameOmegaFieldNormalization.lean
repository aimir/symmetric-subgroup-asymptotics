import SymmetricSubgroupAsymptotics.SimpleGroups.FrobeniusFixedSubfieldGaloisEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Serre.CFSGSerreOrdinaryTwistModels
import TauCeti.Algebra.CharP.Frobenius.Fixed
import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDGroup

/-! Same-omega quadratic-field normalization. The actual closure's q-fixed
field is explicitly the q-fixed subfield INSIDE its q²-fixed field; no
unrelated irreducible quadratic or anisotropic-form recognition is chosen. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalDSameOmegaFieldNormalization
open TauCeti CFSG.RankThree.PartTwo.Census.Carrier.SpinD
variable (q : CFSG.PrimePower) (L : Type) [Field L] [IsAlgClosed L] [CharP L q.prime]

abbrev baseField := frobeniusFixedSubfield L q.prime q.exponent
abbrev quadraticField := frobeniusFixedSubfield L q.prime (2*q.exponent)
abbrev nestedBase := (baseField q L).comap (quadraticField q L).subtype

theorem base_le_quadratic : baseField q L ≤ quadraticField q L :=
  frobeniusFixedSubfield_le_of_dvd ⟨2,by omega⟩

def nestedBaseEquiv : nestedBase q L ≃+* baseField q L where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,base_le_quadratic q L x.property⟩,x.property⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := Subtype.ext rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def quadraticEquivOld : quadraticField q L ≃+* q.Extension 2 :=
  FrobeniusFixedSubfieldGaloisEquivalence.fieldEquiv q.prime (2*q.exponent)
    (by have := q.exponent_pos; omega) (quadraticField q L) (fun _ => Iff.rfl)

instance quadratic_finite : Finite (quadraticField q L) :=
  Finite.of_injective (quadraticEquivOld q L) (quadraticEquivOld q L).injective

def quadraticFrobenius : quadraticField q L ≃+* quadraticField q L :=
  iterateFrobeniusEquiv (quadraticField q L) q.prime q.exponent

theorem quadraticFrobenius_coe (x : quadraticField q L) :
    ((quadraticFrobenius q L x : quadraticField q L) : L) =
      iterateFrobenius L q.prime q.exponent (x : L) := rfl

theorem nested_fixed (x : quadraticField q L) :
    x ∈ nestedBase q L ↔ quadraticFrobenius q L x = x := by
  constructor
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun y : quadraticField q L => (y : L)) h

theorem quadraticEquivOld_frobenius (x : quadraticField q L) :
    quadraticEquivOld q L (quadraticFrobenius q L x) =
      CFSGSerreOrdinaryTwists.definingFieldAutomorphism q 2 (quadraticEquivOld q L x) := by
  change quadraticEquivOld q L (x ^ q.order) = (quadraticEquivOld q L x) ^ q.order
  exact map_pow _ _ _

variable (omega : L)
    (hcycle : iterateFrobenius L q.prime q.exponent
      (iterateFrobenius L q.prime q.exponent omega) = omega)

include hcycle in
theorem omega_mem_quadratic : omega ∈ quadraticField q L := by
  change iterateFrobenius L q.prime (2*q.exponent) omega = omega
  rw [show 2*q.exponent=q.exponent+q.exponent by omega, iterateFrobenius_add_apply]
  exact hcycle

def omegaQuadratic : quadraticField q L := ⟨omega,omega_mem_quadratic q L omega hcycle⟩

theorem omegaQuadratic_cycle : quadraticFrobenius q L
    (quadraticFrobenius q L (omegaQuadratic q L omega hcycle)) = omegaQuadratic q L omega hcycle := by
  apply Subtype.ext
  exact hcycle

theorem same_coefB :
    nestedBaseEquiv q L (coefB (quadraticFrobenius q L).toRingHom (nestedBase q L)
      (nested_fixed q L) (omegaQuadratic_cycle q L omega hcycle)) =
    coefB (iterateFrobenius L q.prime q.exponent) (baseField q L)
      (fun _ => Iff.rfl) hcycle := by
  apply Subtype.ext
  rfl

theorem same_coefC :
    nestedBaseEquiv q L (coefC (quadraticFrobenius q L).toRingHom (nestedBase q L)
      (nested_fixed q L) (omegaQuadratic_cycle q L omega hcycle)) =
    coefC (iterateFrobenius L q.prime q.exponent) (baseField q L)
      (fun _ => Iff.rfl) hcycle := by
  apply Subtype.ext
  rfl

end SymmetricSubgroupAsymptotics.CFSGOrthogonalDSameOmegaFieldNormalization
