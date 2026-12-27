module

public import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffinePrimeDegreeSource
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7OrdinaryNumericalInstances
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Nonbinary.Non2.Non2PreE7RankTailSourceDichotomyClosure
public import SymmetricSubgroupAsymptotics.OrderMoments.LargeSources.Primitive.Affine.PrimitiveAffineCyclicSource

@[expose] public section

/-!
# Weighted sources: `PrimitiveAffinePrimeDegreeSource`

The weighted large residual sector needs the classification sources of `PrimitiveAffinePrimeDegreeSource`
with their per-source envelopes. This file repeats the declarations of `PrimitiveAffinePrimeDegreeSource`
that build those sources, over the weighted source types. Every other declaration is
used from `PrimitiveAffinePrimeDegreeSource`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace PrimitiveAffineProfile
open _root_.SymmetricSubgroupAsymptotics.PrimitiveAffineProfile
variable {L : Type} [Group L] {w : ℕ} [MulAction L (Fin w)]
  [Finite L]
  (P : PrimitiveAffineProfile L (Fin w))
end PrimitiveAffineProfile
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7CompleteSourceNumericalData PreE7CompleteSourceNumericalData.toRankTailOwnerSource PreE7CompressionOrSourceOrYonedaTopData PreE7CompressionOrSourceOrYonedaTopData.toSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData PreE7LocalCompressionOrSourceOrYonedaTopData.imprimitive PreE7LocalCompressionOrSourceOrYonedaTopData.primitive PreE7LocalCompressionOrSourceOrYonedaTopData.source PreE7LocalCompressionOrSourceOrYonedaTopData.toCompressionOrSourceOrYonedaTopData PreE7OrdinaryNumericalSourceData PreE7OrdinaryNumericalSourceData.completeSource PreE7OrdinaryNumericalSourceData.package PreE7OrdinaryNumericalSourceData.semisimple PreE7OrdinaryNumericalSourceData.small PreE7PrimitiveAffineConsumerData PreE7PrimitiveAffineConsumerData.imprimitive PreE7PrimitiveAffineConsumerData.primitive PreE7PrimitiveComponentExhaustionData PreE7PrimitiveComponentExhaustionData.classify PreE7PrimitiveComponentExhaustionData.imprimitive PreE7PrimitiveComponentExhaustionData.primitive PreE7PrimitiveComponentExhaustionData.small PreE7PrimitiveCompressionOrSourceOrYonedaTopData PreE7PrimitiveCompressionOrSourceOrYonedaTopData.imprimitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.primitive PreE7PrimitiveCompressionOrSourceOrYonedaTopData.source PreE7PrimitiveCompressionOrSourceOrYonedaTopData.toLocalCompressionOrSourceOrYonedaTopData PreE7RankTailOwnerSourceData PreE7RankTailOwnerSourceData.b6 PreE7RankTailOwnerSourceData.f20 PreE7RankTailOwnerSourceData.ordinary PreE7RankTailOwnerSourceData.y1 PreE7RankTailSourceOrYonedaTopData PreE7SemisimpleCompleteSourceData PreE7SemisimpleCompleteSourceData.toRankTailOwnerSource PreE7SemisimpleCompressionData PreE7SemisimpleCompressionData.toRankTailOwnerSource PreE7SemisimpleDirectCompleteSourceData PreE7SemisimpleDirectCompleteSourceData.toRankTailOwnerSource PreE7SmallAdditiveData PrimitiveAffineCyclicSource.toRankTailOwnerSource PrimitiveAffineOrderTailSource.toRankTailOwnerSource PrimitiveAffinePrimeDegreeSource.cyclicOwner PrimitiveAffineSolubleSource.toRankTailOwnerSource preE7WidthFourRankTailOwnerSource preE7WidthFourSourceOrYonedaTop primitiveAffineEvenSoluble_rankTailOwnerSourceData primitiveAffinePrimeDegree_rankTailOwnerSourceData
namespace PrimitiveAffinePrimeDegreeSource
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PrimitiveAffinePrimeDegreeSource hiding cyclicOwner
variable {w : ℕ} {U : PreE7NonPairActionClass w}
noncomputable def cyclicOwner
    (P : PrimitiveAffineProfile (preE7NonPairAction w U) (Fin w))
    (x : Fin w) (hw7 : 7 ≤ w) (hw1024 : w < 1024)
    (hcyclic : IsCyclic (preE7NonPairAction w U))
    (hKP : KovacsPraegerAbelianizationBound) :
    PreE7RankTailOwnerSourceData w U :=
  .ordinary .saprim (.small
    (cyclicNumericalData P x hw7 hw1024 hcyclic hKP))

end PrimitiveAffinePrimeDegreeSource
/-- Every retained prime-degree primitive affine action between degrees seven
and `1023` supplies the concrete cyclic-complement SAPRIM source. -/
noncomputable def primitiveAffinePrimeDegree_rankTailOwnerSourceData
    {w : ℕ} (U : PreE7NonPairActionClass w)
    (hwprime : w.Prime) (hw7 : 7 ≤ w) (hw1024 : w < 1024)
    (hprimitive : MulAction.IsPreprimitive
      (preE7NonPairAction w U) (Fin w))
    (P : PrimitiveAffineProfile (preE7NonPairAction w U) (Fin w))
    (hKP : KovacsPraegerAbelianizationBound) :
    PreE7RankTailOwnerSourceData w U := by
  let x : Fin w := ⟨0, by omega⟩
  let hcyclic : IsCyclic (P.complement x) :=
    P.complement_isCyclic_of_degree_prime x hwprime
  by_cases hnontrivial : Nontrivial (P.complement x)
  · letI : Nontrivial (P.complement x) := hnontrivial
    letI : IsCyclic (P.complement x) := hcyclic
    letI : CommGroup (P.complement x) := IsCyclic.commGroup
    letI : Group.IsSolvable (P.complement x) :=
      Group.isSolvable_of_comm (fun a b => mul_comm a b)
    let D : SolubleDerivedLength (P.complement x) :=
      Classical.choice (SolubleDerivedLength.nonempty _ inferInstance)
    exact PrimitiveAffineCyclicSource.toRankTailOwnerSource
      P (by omega) hw1024 hprimitive x D hcyclic hKP
  · have hsub : Subsingleton (P.complement x) :=
      not_nontrivial_iff_subsingleton.mp hnontrivial
    letI : Subsingleton (P.complement x) := hsub
    letI : IsCyclic P.V := P.translation_isCyclic_of_degree_prime x hwprime
    have hcomp : Nat.card (P.complement x) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    have hfactor := (P.isComplement'_complement x).card_mul
    have hcard : Nat.card P.V = Nat.card (preE7NonPairAction w U) := by
      rw [hcomp, mul_one] at hfactor
      exact hfactor
    have hsurj : Function.Surjective P.V.subtype :=
      (Nat.bijective_iff_injective_and_card P.V.subtype).2
        ⟨Subtype.val_injective, hcard⟩ |>.2
    have hcyclicU : IsCyclic (preE7NonPairAction w U) :=
      isCyclic_of_surjective P.V.subtype hsurj
    exact PrimitiveAffinePrimeDegreeSource.cyclicOwner
      P x hw7 hw1024 hcyclicU hKP

end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
end
