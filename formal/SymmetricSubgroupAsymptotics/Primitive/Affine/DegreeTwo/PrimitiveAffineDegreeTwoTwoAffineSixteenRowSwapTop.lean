import SymmetricSubgroupAsymptotics.Binary.BinaryDiagonalSwapPermutation
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoTwoAffineSixteenDiagonalTops
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightAffineSocles
import SymmetricSubgroupAsymptotics.Binary.BinaryDiagonalSwapAffineGeneration
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightRow19AffineTop
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoTwoAffineSixteenInterfaces
section

/-! Exact diagonal/swap coordinates for the retained two-affine row2.
Only the short generator bindings are finite checks. Translation closure
uses the already checked Singer orbit, not a table of group elements. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow2SwapTop

open SemidirectProduct
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open PrimitiveAffineDegreeTwoPairedEightAffineTops

abbrev R := Row18.linearGroup
abbrev V := Multiplicative Vector
abbrev φ := AffineModel.linAut R
abbrev Model := BinaryDiagonalSwap.Model φ
abbrev Top := DegreeTwoTwoAffineSixteenInterfaces.row2.top

def singerElement : R := ⟨singer, Row18.singer_mem⟩
def linearInr : R →* Model :=
  (inr : R × BinaryDiagonalSwap.Binary →* Model).comp
    (MonoidHom.inl R BinaryDiagonalSwap.Binary)
def firstTranslation : V →* Model :=
  (inl : V × V →* Model).comp (MonoidHom.inl V V)

def localPointChart : Fin 8 ≃ Vector :=
  PrimitiveAffineDegreeTwoTwoAffineSixteenDiagonalTops.Row1.localChart.trans
    pointEquiv.symm

def pointChart : Fin 16 ≃ Vector ⊕ Vector :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr localPointChart localPointChart)

def literalAction : Model →* Equiv.Perm (Fin 16) :=
  pointChart.symm.permCongrHom.toMonoidHom.comp
    (BinaryDiagonalSwap.permutationAction φ (AffineModel.action R))

theorem literalAction_injective : Function.Injective literalAction :=
  pointChart.symm.permCongrHom.injective.comp
    (BinaryDiagonalSwap.permutationAction_injective φ _ (AffineModel.action_injective R))

def vector (n : ℕ) : V := Multiplicative.ofAdd (binaryVectorOfMask 3 n)

def modelGenerators : Fin 11 → Model :=
  ![inl (vector 3, 1), inl (vector 6, 1), inl (vector 1, 1),
    inl (1, vector 3), inl (1, vector 6), inl (1, vector 1),
    inl (vector 1, 1), inl (vector 4, 1), inl (vector 7, 1),
    linearInr singerElement,
    ⟨(vector 7, 1), (singerElement ^ 5, C2Wreath.gen)⟩]

theorem generators_binding (i : Fin 11) :
    literalAction (modelGenerators i) = DegreeTwoTwoAffineSixteenInterfaces.row2Generators i := by
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

theorem linear_singer_binding : literalAction (linearInr singerElement) =
    DegreeTwoTwoAffineSixteenInterfaces.row2Generators 9 := generators_binding 9

theorem first_translation_binding :
    literalAction (firstTranslation (Multiplicative.ofAdd firstVector)) =
      DegreeTwoTwoAffineSixteenInterfaces.row2Generators 2 := generators_binding 2

def swapWord : Equiv.Perm (Fin 16) :=
  DegreeTwoTwoAffineSixteenInterfaces.row2Generators 9 ^ 2 *
    DegreeTwoTwoAffineSixteenInterfaces.row2Generators 8 *
    DegreeTwoTwoAffineSixteenInterfaces.row2Generators 10

theorem swap_binding : literalAction (inr (1, C2Wreath.gen)) = swapWord := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

private theorem first_conjugate (r : R) (v : V) :
    linearInr r * firstTranslation v * (linearInr r)⁻¹ =
      firstTranslation (φ r v) := by
  change (inr (r, 1) : Model) * inl (v, 1) * (inr (r, 1))⁻¹ = _
  rw [BinaryDiagonalSwap.conj_inl, right_inr, BinaryDiagonalSwap.action_one, map_one]
  rfl

theorem action_range : literalAction.range = Top := by
  let K : Subgroup Model := Top.comap literalAction
  have hg (i : Fin 11) : DegreeTwoTwoAffineSixteenInterfaces.row2Generators i ∈ Top :=
    Subgroup.subset_closure (Set.mem_range_self i)
  have hs : linearInr singerElement ∈ K := by
    change literalAction (linearInr singerElement) ∈ Top
    rw [linear_singer_binding]
    exact hg 9
  have ht : firstTranslation (Multiplicative.ofAdd firstVector) ∈ K := by
    change literalAction (firstTranslation (Multiplicative.ofAdd firstVector)) ∈ Top
    rw [first_translation_binding]
    exact hg 2
  have hswap : (inr (1, C2Wreath.gen) : Model) ∈ K := by
    change literalAction (inr (1, C2Wreath.gen)) ∈ Top
    rw [swap_binding]
    exact Top.mul_mem (Top.mul_mem (Top.pow_mem (hg 9) 2) (hg 8)) (hg 10)
  have hlinear (r : R) : linearInr r ∈ K := by
    have hr : r.1 ∈ Subgroup.zpowers singer := by
      rw [← Row18.linearGroup_eq_zpowers]
      exact r.2
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hr
    have heq : singerElement ^ z = r := Subtype.ext hz
    rw [← heq, map_zpow]
    exact K.zpow_mem hs z
  have hfirst (v : V) : firstTranslation v ∈ K := by
    by_cases hv : Multiplicative.toAdd v = 0
    · have heq : v = 1 := Multiplicative.toAdd.injective hv
      rw [heq, map_one]
      exact K.one_mem
    obtain ⟨i, hi⟩ := singer_nonzero_orbit firstVector (Multiplicative.toAdd v)
      firstVector_ne_zero hv
    have hc := K.mul_mem (K.mul_mem (hlinear (singerElement ^ i.val)) ht)
      (K.inv_mem (hlinear (singerElement ^ i.val)))
    rw [first_conjugate] at hc
    have heq : φ (singerElement ^ i.val) (Multiplicative.ofAdd firstVector) = v := by
      apply Multiplicative.toAdd.injective
      exact hi
    exact heq ▸ hc
  have hsecond (v : V) : (inl (1, v) : Model) ∈ K := by
    have hc := K.mul_mem (K.mul_mem hswap (hfirst v)) (K.inv_mem hswap)
    change (inr (1, C2Wreath.gen) : Model) * inl (v, 1) *
      (inr (1, C2Wreath.gen))⁻¹ ∈ K at hc
    rw [BinaryDiagonalSwap.conj_inl, right_inr, BinaryDiagonalSwap.action_swap,
      map_one] at hc
    exact hc
  have htranslations (v : V × V) : (inl v : Model) ∈ K := by
    have h := K.mul_mem (hfirst v.1) (hsecond v.2)
    change (inl (v.1, 1) : Model) * inl (1, v.2) ∈ K at h
    rw [← map_mul] at h
    simpa only [Prod.mk_mul_mk, mul_one, one_mul, Prod.eta] using! h
  have hcomplement (r : R × BinaryDiagonalSwap.Binary) : (inr r : Model) ∈ K := by
    rcases r with ⟨r, c⟩
    rcases C2Wreath.cases c with rfl | rfl
    · exact hlinear r
    · have h := K.mul_mem (hlinear r) hswap
      change (inr (r, 1) : Model) * inr (1, C2Wreath.gen) ∈ K at h
      rw [← map_mul] at h
      simpa only [Prod.mk_mul_mk, mul_one, one_mul] using! h
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    change g ∈ K
    rw [← inl_left_mul_inr_right g]
    exact K.mul_mem (htranslations g.left) (hcomplement g.right)
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨modelGenerators i, generators_binding i⟩

/-- Exact equivalence to the original retained row2 top. -/
def modelEquiv : Model ≃* Top :=
  (MonoidHom.ofInjective (f := literalAction) literalAction_injective).trans
    (MulEquiv.subgroupCongr action_range)

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow2SwapTop
end SymmetricSubgroupAsymptotics

end

end

section

/-! Exact shared diagonal/swap model for the retained two-affine row6. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow6SwapTop

open SemidirectProduct
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open PrimitiveAffineDegreeTwoPairedEightAffineTops

abbrev R := PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.linearGroup
abbrev V := Multiplicative Vector
abbrev φ := AffineModel.linAut R
abbrev Model := BinaryDiagonalSwap.Model φ
abbrev Top := DegreeTwoTwoAffineSixteenInterfaces.row6.top

def singerElement : R := ⟨singer, PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.singer_mem⟩
def frobeniusElement : R :=
  ⟨PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.frobenius,
    PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.frobenius_mem⟩

def pointChart : Fin 16 ≃ Vector ⊕ Vector :=
  PrimitiveAffineDegreeTwoTwoAffineSixteenRow2SwapTop.pointChart

def literalAction : Model →* Equiv.Perm (Fin 16) :=
  pointChart.symm.permCongrHom.toMonoidHom.comp
    (BinaryDiagonalSwap.permutationAction φ (AffineModel.action R))

theorem literalAction_injective : Function.Injective literalAction :=
  pointChart.symm.permCongrHom.injective.comp
    (BinaryDiagonalSwap.permutationAction_injective φ _ (AffineModel.action_injective R))

def vector (n : ℕ) : V := Multiplicative.ofAdd (binaryVectorOfMask 3 n)

def modelGenerators : Fin 12 → Model :=
  ![inl (vector 3, 1), inl (vector 6, 1), inl (vector 1, 1),
    inl (1, vector 3), inl (1, vector 6), inl (1, vector 1),
    inl (vector 1, 1), inl (vector 4, 1), inl (vector 7, 1),
    BinaryDiagonalSwap.affineDiagonal R singerElement,
    BinaryDiagonalSwap.affineDiagonal R (singerElement ^ 5 * frobeniusElement),
    ⟨(vector 2, 1), (singerElement * frobeniusElement, C2Wreath.gen)⟩]

theorem generators_binding (i : Fin 12) :
    literalAction (modelGenerators i) = DegreeTwoTwoAffineSixteenInterfaces.row6Generators i := by
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def literalFrobenius : Equiv.Perm (Fin 16) :=
  DegreeTwoTwoAffineSixteenInterfaces.row6Generators 9 ^ 2 *
    DegreeTwoTwoAffineSixteenInterfaces.row6Generators 10

theorem linear_generator_words (i : Fin 2) :
    literalAction (BinaryDiagonalSwap.affineDiagonal R
      ⟨PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.linearGenerators i,
        Subgroup.subset_closure (Set.mem_range_self i)⟩) =
      ![DegreeTwoTwoAffineSixteenInterfaces.row6Generators 9, literalFrobenius] i := by
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def swapWord : Equiv.Perm (Fin 16) :=
  (DegreeTwoTwoAffineSixteenInterfaces.row6Generators 9 ^ 3 *
      DegreeTwoTwoAffineSixteenInterfaces.row6Generators 10)⁻¹ *
    (DegreeTwoTwoAffineSixteenInterfaces.row6Generators 6 *
      DegreeTwoTwoAffineSixteenInterfaces.row6Generators 7 *
      DegreeTwoTwoAffineSixteenInterfaces.row6Generators 8) *
    DegreeTwoTwoAffineSixteenInterfaces.row6Generators 11

theorem swap_binding : literalAction (inr (1, C2Wreath.gen)) = swapWord := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem action_range : literalAction.range = Top := by
  let K : Subgroup Model := Top.comap literalAction
  have hg (i : Fin 12) : DegreeTwoTwoAffineSixteenInterfaces.row6Generators i ∈ Top :=
    Subgroup.subset_closure (Set.mem_range_self i)
  have hf : literalFrobenius ∈ Top := Top.mul_mem (Top.pow_mem (hg 9) 2) (hg 10)
  have hlinear (r : R) : BinaryDiagonalSwap.affineDiagonal R r ∈ K := by
    apply BinaryDiagonalSwap.hom_mem_of_closure_generators
      PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.linearGenerators
      (literalAction.comp (BinaryDiagonalSwap.affineDiagonal R)) Top _ r
    intro i
    change literalAction (BinaryDiagonalSwap.affineDiagonal R _) ∈ Top
    rw [linear_generator_words]
    fin_cases i
    · exact hg 9
    · exact hf
  have ht : BinaryDiagonalSwap.affineFirstTranslation R
      (Multiplicative.ofAdd firstVector) ∈ K := by
    change literalAction (modelGenerators 2) ∈ Top
    rw [generators_binding]
    exact hg 2
  have hswap : (inr (1, C2Wreath.gen) : Model) ∈ K := by
    change literalAction (inr (1, C2Wreath.gen)) ∈ Top
    rw [swap_binding]
    exact Top.mul_mem
      (Top.mul_mem (Top.inv_mem (Top.mul_mem (Top.pow_mem (hg 9) 3) (hg 10)))
        (Top.mul_mem (Top.mul_mem (hg 6) (hg 7)) (hg 8))) (hg 11)
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact BinaryDiagonalSwap.affine_model_mem_of_generators R
      PrimitiveAffineDegreeTwoPairedEightRow19AffineTop.singer_mem K hlinear ht hswap g
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨modelGenerators i, generators_binding i⟩

def modelEquiv : Model ≃* Top :=
  (MonoidHom.ofInjective (f := literalAction) literalAction_injective).trans
    (MulEquiv.subgroupCongr action_range)

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow6SwapTop
end SymmetricSubgroupAsymptotics

end

end

section

/-! Exact shared diagonal/swap model for the retained two-affine row13. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace PrimitiveAffineDegreeTwoTwoAffineSixteenRow13SwapTop

open SemidirectProduct
open Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer
open PrimitiveAffineDegreeTwoPairedEightAffineTops

abbrev R := Row20.linearGroup
abbrev V := Multiplicative Vector
abbrev φ := AffineModel.linAut R
abbrev Model := BinaryDiagonalSwap.Model φ
abbrev Top := DegreeTwoTwoAffineSixteenInterfaces.row13.top

def singerElement : R := ⟨singer, Row20.singer_mem⟩
def swapElement : R := ⟨swap, Row20.swap_mem⟩
def transvection : R := singerElement ^ 4 * swapElement * (singerElement ^ 4)⁻¹
def coordinateRotation : R := (transvection * singerElement) ^ 2
def upperSwap : R := coordinateRotation * swapElement * coordinateRotation⁻¹

def pointChart : Fin 16 ≃ Vector ⊕ Vector :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr pointEquiv.symm pointEquiv.symm)

def literalAction : Model →* Equiv.Perm (Fin 16) :=
  pointChart.symm.permCongrHom.toMonoidHom.comp
    (BinaryDiagonalSwap.permutationAction φ (AffineModel.action R))

theorem literalAction_injective : Function.Injective literalAction :=
  pointChart.symm.permCongrHom.injective.comp
    (BinaryDiagonalSwap.permutationAction_injective φ _ (AffineModel.action_injective R))

def vector (n : ℕ) : V := Multiplicative.ofAdd (binaryVectorOfMask 3 n)

def modelGenerators : Fin 12 → Model :=
  ![inl (vector 1, 1), inl (vector 4, 1), inl (vector 2, 1),
    inl (1, vector 1), inl (1, vector 4), inl (1, vector 2),
    inl (vector 1, 1), inl (vector 2, 1), inl (vector 4, 1),
    BinaryDiagonalSwap.affineDiagonal R transvection,
    BinaryDiagonalSwap.affineDiagonal R coordinateRotation,
    ⟨(vector 7, 1), (upperSwap, C2Wreath.gen)⟩]

theorem generators_binding (i : Fin 12) :
    literalAction (modelGenerators i) = DegreeTwoTwoAffineSixteenInterfaces.row13Generators i := by
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def literalSinger : Equiv.Perm (Fin 16) :=
  DegreeTwoTwoAffineSixteenInterfaces.row13Generators 9 *
    DegreeTwoTwoAffineSixteenInterfaces.row13Generators 10 ^ 2

def literalSwap : Equiv.Perm (Fin 16) :=
  (literalSinger ^ 4)⁻¹ * DegreeTwoTwoAffineSixteenInterfaces.row13Generators 9 *
    literalSinger ^ 4

theorem linear_generator_words (i : Fin 2) :
    literalAction (BinaryDiagonalSwap.affineDiagonal R
      ⟨Row20.linearGenerators i, Subgroup.subset_closure (Set.mem_range_self i)⟩) =
        ![literalSinger, literalSwap] i := by
  apply Equiv.ext
  intro x
  revert i x
  decide +kernel

def swapWord : Equiv.Perm (Fin 16) :=
  (DegreeTwoTwoAffineSixteenInterfaces.row13Generators 10 * literalSwap *
      (DegreeTwoTwoAffineSixteenInterfaces.row13Generators 10)⁻¹)⁻¹ *
    (DegreeTwoTwoAffineSixteenInterfaces.row13Generators 6 *
      DegreeTwoTwoAffineSixteenInterfaces.row13Generators 7 *
      DegreeTwoTwoAffineSixteenInterfaces.row13Generators 8) *
    DegreeTwoTwoAffineSixteenInterfaces.row13Generators 11

theorem swap_binding : literalAction (inr (1, C2Wreath.gen)) = swapWord := by
  apply Equiv.ext
  intro x
  revert x
  decide +kernel

theorem action_range : literalAction.range = Top := by
  let K : Subgroup Model := Top.comap literalAction
  have hg (i : Fin 12) : DegreeTwoTwoAffineSixteenInterfaces.row13Generators i ∈ Top :=
    Subgroup.subset_closure (Set.mem_range_self i)
  have hs : literalSinger ∈ Top := Top.mul_mem (hg 9) (Top.pow_mem (hg 10) 2)
  have hb : literalSwap ∈ Top :=
    Top.mul_mem (Top.mul_mem (Top.inv_mem (Top.pow_mem hs 4)) (hg 9)) (Top.pow_mem hs 4)
  have hlinear (r : R) : BinaryDiagonalSwap.affineDiagonal R r ∈ K := by
    apply BinaryDiagonalSwap.hom_mem_of_closure_generators Row20.linearGenerators
      (literalAction.comp (BinaryDiagonalSwap.affineDiagonal R)) Top _ r
    intro i
    change literalAction (BinaryDiagonalSwap.affineDiagonal R _) ∈ Top
    rw [linear_generator_words]
    fin_cases i
    · exact hs
    · exact hb
  have ht : BinaryDiagonalSwap.affineFirstTranslation R
      (Multiplicative.ofAdd firstVector) ∈ K := by
    change literalAction (modelGenerators 0) ∈ Top
    rw [generators_binding]
    exact hg 0
  have hswap : (inr (1, C2Wreath.gen) : Model) ∈ K := by
    change literalAction (inr (1, C2Wreath.gen)) ∈ Top
    rw [swap_binding]
    exact Top.mul_mem
      (Top.mul_mem (Top.inv_mem (Top.mul_mem (Top.mul_mem (hg 10) hb) (Top.inv_mem (hg 10))))
        (Top.mul_mem (Top.mul_mem (hg 6) (hg 7)) (hg 8))) (hg 11)
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact BinaryDiagonalSwap.affine_model_mem_of_generators R Row20.singer_mem
      K hlinear ht hswap g
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨modelGenerators i, generators_binding i⟩

def modelEquiv : Model ≃* Top :=
  (MonoidHom.ofInjective (f := literalAction) literalAction_injective).trans
    (MulEquiv.subgroupCongr action_range)

end PrimitiveAffineDegreeTwoTwoAffineSixteenRow13SwapTop
end SymmetricSubgroupAsymptotics

end

end
