module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! A tiny explicit certificate field for the selected Ree F4(8) word.
The polynomial-basis encoding is F2[T]/(T^3+T+1). Only the eight field
elements and the minimal field laws are checked; no group is enumerated. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SymmetricSubgroupAsymptotics.CFSGReeFFourFieldEightCertificateField

structure Element where
  bits : Fin 8
  deriving DecidableEq, Fintype

def ofBits (i : Fin 8) : Element := ⟨i⟩

def reduce (n : ℕ) : Element := ⟨⟨n%8,Nat.mod_lt _ (by decide)⟩⟩
def twice (a : ℕ) : ℕ := if a < 4 then 2*a else Nat.xor (2*a) 11
def mulAux : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,a,b => Nat.xor (if b%2=1 then a else 0) (mulAux n (twice a) (b/2))
def rawMul (a b : Element) : Element := reduce (mulAux 3 a.bits.val b.bits.val)
def rawInv (a : Element) : Element :=
  let a2 := rawMul a a
  rawMul (rawMul a2 a2) a2

instance zero : Zero Element := ⟨ofBits 0⟩
instance one : One Element := ⟨ofBits 1⟩
instance add : Add Element := ⟨fun a b => reduce (Nat.xor a.bits.val b.bits.val)⟩
instance mul : Mul Element := ⟨rawMul⟩
instance neg : Neg Element := ⟨fun a => a⟩
instance inv : Inv Element := ⟨rawInv⟩

instance field : Field Element := Field.ofMinimalAxioms Element
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by exact ⟨0,1,by decide +kernel⟩)

instance charTwo : CharP Element 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by decide +kernel)

theorem card : Nat.card Element = 8 := by
  simpa only [Nat.card_eq_fintype_card] using!
    (show Fintype.card Element = 8 from by decide +kernel)

def generator : Element := ofBits 2

theorem generator_cubic : generator^3+generator+1 = 0 := by decide +kernel

theorem generator_ne_zero : generator ≠ 0 := by decide +kernel

theorem generator_ne_one : generator ≠ 1 := by decide +kernel

end SymmetricSubgroupAsymptotics.CFSGReeFFourFieldEightCertificateField
