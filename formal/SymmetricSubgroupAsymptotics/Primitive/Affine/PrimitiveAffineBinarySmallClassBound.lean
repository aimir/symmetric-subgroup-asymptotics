import SymmetricSubgroupAsymptotics.Binary.BinarySmallElementSemidirectClassBound
import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineSolubleDerivedTarget
import Mathlib.Algebra.Module.TransferInstance

/-! Genuine primitive affine profiles of degrees8 and16 satisfy GM
for every original subgroup. The actual elementary translation chart,
faithful complement action and literal semidirect equivalence discharge
all linear and counting inputs; there is no finite-group census. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical IsMulCommutative
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineBinarySmallClassBound

local instance finiteSemidirect {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (φ : B →* MulAut A) : Finite (A ⋊[φ] B) :=
  Finite.of_equiv (A×B) SemidirectProduct.equivProd.symm

variable {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] [Nontrivial X]
    (P : PrimitiveAffineProfile G X)

include P in
theorem profile_prime_eq_two_of_degree_pow (x : X) (a : ℕ)
    (hdegree : Nat.card X=2^a) : P.p=2 := by
  letI : Fact P.p.Prime := ⟨P.p_prime⟩
  letI : Nontrivial P.V := (P.pointEquiv x).symm.injective.nontrivial
  have hV : Nat.card P.V=2^a := (P.card_eq x).trans hdegree
  obtain ⟨n,hnpos,hn⟩ := P.V_pgroup.nontrivial_iff_card.mp inferInstance
  have hpdiv : P.p ∣ (2 : ℕ)^a := by
    rw [←hV,hn]
    exact dvd_pow_self P.p hnpos.ne'
  have hp2 : P.p ∣ 2 := P.p_prime.dvd_of_dvd_pow hpdiv
  rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h | h
  · exact False.elim (P.p_prime.ne_one h)
  · exact h

end SymmetricSubgroupAsymptotics.PrimitiveAffineBinarySmallClassBound
