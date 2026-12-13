import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Basic

/-! A permutation of `Fin n`, `n ≤ 256`, stored as two numbers with one byte per point (the table and its inverse), so
that the kernel can look up values with binary arithmetic. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.PackedPermutation

def look (n : ℕ) [NeZero n] (T : ℕ) (x : Fin n) : Fin n := Fin.ofNat n ((T >>> (8 * x.val)) % 256)

def perm (n : ℕ) [NeZero n] (A B : ℕ) (h : ∀ x, look n B (look n A x) = x) (h' : ∀ x, look n A (look n B x) = x) :
    Equiv.Perm (Fin n) := ⟨look n A, look n B, h, h'⟩

end SymmetricSubgroupAsymptotics.PackedPermutation
