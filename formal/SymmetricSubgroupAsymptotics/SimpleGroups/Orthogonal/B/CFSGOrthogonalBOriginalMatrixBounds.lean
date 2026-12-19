module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBCharTwoProjectiveEquiv
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBOuterCardinality
public import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticIndexStarLower
public import SymmetricSubgroupAsymptotics.SimpleGroups.Symplectic.CFSGSymplecticOuterCardinality
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGFiniteFieldAutomorphismsParameters
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport

@[expose] public section

/-! Uniform ORIGINAL B model bounds through its actual two natural
realizations. Characteristic two lands in the literal C elementary
quotient, whose simplicity is transported from B; simplicity of an
independent original C model is never assumed. Odd characteristic uses
the proved original B projective equivalence. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalBOriginalMatrixBounds
open CFSGOrthogonalBSerreMatrices CFSGReduction PrimitiveSocleRawStructure

private theorem two_ne_zero (q : CFSG.PrimePower) (hq : q.prime≠2) : (2 : q.Field)≠0 := by
  intro he
  have hd : q.prime∣2 := (CharP.cast_eq_zero_iff q.Field q.prime 2).mp he
  exact hq ((Nat.prime_dvd_prime_iff_eq q.prime_isPrime Nat.prime_two).mp hd)

private theorem map_ne_top {A B : Type} [Group A] [Group B]
    (e : A≃*B) (H : Subgroup A) (hH : H≠⊤) : H.map e.toMonoidHom≠⊤ := by
  intro ht
  apply hH
  apply Subgroup.map_injective (f:=e.toMonoidHom) e.injective
  exact ht.trans (Subgroup.map_top_of_surjective e.toMonoidHom e.surjective).symm

theorem typeB_outer_card_le_three_exponent (r : ℕ) (hr : 3 ≤ r) (q : CFSG.PrimePower)
    [IsSimpleGroup (CFSG.Models.B r q)] :
    Nat.card (Outer (CFSG.Models.B r q)) ≤ 3*q.exponent := by
  obtain ⟨s,rfl⟩ : ∃ s : ℕ, r=s+3 := ⟨r-3,by omega⟩
  by_cases hq : q.prime=2
  · letI : CharP q.Field 2 := by rw [←hq]; infer_instance
    let e := serreProjectiveEquivSymplecticProjective_charTwo q.Field (s+2) (by omega)
    letI : IsSimpleGroup (CFSGSymplecticSerreMatrices.elementaryProjective q.Field (s+3)) :=
      e.symm.isSimpleGroup
    rw [CFSGReduction.outer_card_congr e]
    simpa only [Nat.add_assoc,Nat.reduceAdd,CFSGFiniteFieldAutomorphisms.primePower_card_ringAut q]
      using! CFSGSymplecticPointRootLabels.binary_outer_card_le (K:=q.Field) (s+2) (by omega)
  · have ho := (typeB_odd_outer_card_le (s+3) (by omega) q (two_ne_zero q hq)).trans
      (Nat.mul_le_mul_right (Nat.card (q.Field≃+*q.Field)) (by decide : 2≤3))
    simpa only [CFSGFiniteFieldAutomorphisms.primePower_card_ringAut q] using! ho

end SymmetricSubgroupAsymptotics.CFSGOrthogonalBOriginalMatrixBounds
