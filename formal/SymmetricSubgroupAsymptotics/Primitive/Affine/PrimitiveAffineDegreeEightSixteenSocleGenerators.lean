import SymmetricSubgroupAsymptotics.Primitive.Affine.PrimitiveAffineBinaryExceptionalLocal
import SymmetricSubgroupAsymptotics.Primitive.Affine.WholeLinearKernelSocleSharing

/-!
# Whole-socle generators in affine degrees eight and sixteen

This is the thin consumer of the literal local calculation.  The checked
whole-kernel theorem shares generator slots between the socle carried by the
actual translation intersection and the socle centralized by the retained
linear core.  The latter embeds in a section of the actual permutation top.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics
namespace Non2UnipotentPrefixFiniteMenu
namespace PrimitiveAffineImprimitiveBlockTransfer

variable {w : ℕ} {U : PreE7NonPairActionClass w}
  {basePoint : Fin w}
  (block : OriginalMinimalBlock
    (A := preE7NonPairAction w U) basePoint)
  (P : PrimitiveAffineProfile block.Component block.Fibre)
  [Nontrivial block.Fibre]

/-! ## Literal whole core and block-top section -/

abbrev binaryAffineCorePreimage :
    Subgroup (preE7NonPairAction w U) :=
  (binaryAffineLinearBlockKernel block P).comap
    (QuotientGroup.mk' (E block P))

instance binaryAffineCorePreimage_normal :
    (binaryAffineCorePreimage block P).Normal := by
  dsimp only [binaryAffineCorePreimage]
  infer_instance

def binaryAffineOriginalTopMap :
    preE7NonPairAction w U →* block.Top :=
  (binaryAffineQuotientTopMap block P).comp
    (QuotientGroup.mk' (E block P))

theorem binaryAffineOriginalTopMap_surjective :
    Function.Surjective (binaryAffineOriginalTopMap block P) :=
  (binaryAffineQuotientTopMap_surjective block P).comp
    (QuotientGroup.mk'_surjective (E block P))

theorem binaryAffineOriginalTopMap_ker :
    (binaryAffineOriginalTopMap block P).ker =
      binaryAffineCorePreimage block P := by
  rfl

instance binaryAffineTopImage_normal
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U)) :
    ((binaryAffineCorePreimage block P ⊔ N.1).map
      (binaryAffineOriginalTopMap block P)).Normal :=
  Subgroup.Normal.map inferInstance (binaryAffineOriginalTopMap block P)
    (binaryAffineOriginalTopMap_surjective block P)

abbrev binaryAffineRetainedCore
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U)) :
    Subgroup (preE7NonPairAction w U ⧸ N.1) :=
  (binaryAffineCorePreimage block P).map (QuotientGroup.mk' N.1)

instance binaryAffineRetainedCore_normal
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U)) :
    (binaryAffineRetainedCore block P N).Normal :=
  Subgroup.Normal.map inferInstance (QuotientGroup.mk' N.1)
    (QuotientGroup.mk'_surjective N.1)

def binaryAffineRetainedTopMap
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U)) :
    (preE7NonPairAction w U ⧸ N.1) →*
      preE7NonPairAction w U ⧸
        (binaryAffineCorePreimage block P ⊔ N.1) :=
  QuotientGroup.lift N.1
    (QuotientGroup.mk' (binaryAffineCorePreimage block P ⊔ N.1)) (by
      rw [QuotientGroup.ker_mk']
      exact le_sup_right)

theorem binaryAffineRetainedTopMap_surjective
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U)) :
    Function.Surjective (binaryAffineRetainedTopMap block P N) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
    (binaryAffineCorePreimage block P ⊔ N.1) q
  exact ⟨QuotientGroup.mk' N.1 g, rfl⟩

theorem binaryAffineRetainedTopMap_ker
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U)) :
    (binaryAffineRetainedTopMap block P N).ker =
      binaryAffineRetainedCore block P N := by
  rw [binaryAffineRetainedTopMap, QuotientGroup.ker_lift,
    QuotientGroup.ker_mk', Subgroup.map_sup,
    QuotientGroup.map_mk'_self, sup_bot_eq]

def binaryAffineRestrictedRetainedTopMap
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U))
    (H : Subgroup (preE7NonPairAction w U ⧸ N.1)) :
    H →* preE7NonPairAction w U ⧸
      (binaryAffineCorePreimage block P ⊔ N.1) :=
  (binaryAffineRetainedTopMap block P N).comp H.subtype

theorem binaryAffineRestrictedRetainedTopMap_injective_of_disjoint
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U))
    (H : Subgroup (preE7NonPairAction w U ⧸ N.1))
    (hdisjoint : H ⊓ binaryAffineRetainedCore block P N = ⊥) :
    Function.Injective
      (binaryAffineRestrictedRetainedTopMap block P N H) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply le_antisymm
  · intro x hx
    have hxD : (x.1 : preE7NonPairAction w U ⧸ N.1) ∈
        binaryAffineRetainedCore block P N := by
      rw [← binaryAffineRetainedTopMap_ker block P N]
      exact MonoidHom.mem_ker.mp hx
    have hxInf : (x.1 : preE7NonPairAction w U ⧸ N.1) ∈
        H ⊓ binaryAffineRetainedCore block P N := ⟨x.2, hxD⟩
    rw [hdisjoint] at hxInf
    exact Subtype.ext (Subgroup.mem_bot.mp hxInf)
  · exact bot_le

def binaryAffineRetainedTopEquivBlockQuotient
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U)) :
    (preE7NonPairAction w U ⧸
        (binaryAffineCorePreimage block P ⊔ N.1)) ≃*
      (block.Top ⧸
        ((binaryAffineCorePreimage block P ⊔ N.1).map
          (binaryAffineOriginalTopMap block P))) :=
  quotientEquivOfKerLe (binaryAffineOriginalTopMap block P)
    (binaryAffineOriginalTopMap_surjective block P)
    (binaryAffineCorePreimage block P ⊔ N.1) (by
      rw [binaryAffineOriginalTopMap_ker block P]
      exact le_sup_left)

def binaryAffinePermutationTopSectionMap
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U)) :
    block.Top →*
      preE7NonPairAction w U ⧸
        (binaryAffineCorePreimage block P ⊔ N.1) :=
  (binaryAffineRetainedTopEquivBlockQuotient
      (block := block) (P := P) N).symm.toMonoidHom.comp
    (QuotientGroup.mk'
      ((binaryAffineCorePreimage block P ⊔ N.1).map
        (binaryAffineOriginalTopMap block P)))

theorem binaryAffinePermutationTopSectionMap_surjective
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U)) :
    Function.Surjective (binaryAffinePermutationTopSectionMap block P N) :=
  (binaryAffineRetainedTopEquivBlockQuotient
      (block := block) (P := P) N).symm.surjective.comp
    (QuotientGroup.mk'_surjective
      ((binaryAffineCorePreimage block P ⊔ N.1).map
        (binaryAffineOriginalTopMap block P)))

theorem binaryAffineCoreDisjoint_normalGen_le
    (hgen : PermutationSubgroupGeneratorBound)
    (N : BinaryAffineLiteralNormalAxis (preE7NonPairAction w U))
    (H : Subgroup (preE7NonPairAction w U ⧸ N.1)) [H.Normal]
    (hdisjoint : H ⊓ binaryAffineRetainedCore block P N = ⊥) :
    MarkedC4.normalGen H ≤ Nat.card block.Points := by
  let pointEquiv : block.Points ≃ Fin (Nat.card block.Points) :=
    Finite.equivFin block.Points
  let τ : block.Top →* Equiv.Perm (Fin (Nat.card block.Points)) :=
    pointEquiv.permCongrHom.toMonoidHom.comp block.Top.subtype
  have hτ : Function.Injective τ :=
    pointEquiv.permCongrHom.injective.comp Subtype.val_injective
  let R : Subgroup (Equiv.Perm (Fin (Nat.card block.Points))) := τ.range
  let eR : block.Top ≃* R := MulEquiv.ofBijective τ.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hτ,
      τ.rangeRestrict_surjective⟩
  let q : R →*
      preE7NonPairAction w U ⧸
        (binaryAffineCorePreimage block P ⊔ N.1) :=
    (binaryAffinePermutationTopSectionMap block P N).comp
      eR.symm.toMonoidHom
  have hq : Function.Surjective q :=
    (binaryAffinePermutationTopSectionMap_surjective block P N).comp
      eR.symm.surjective
  exact normalGen_normalSubgroup_le_degree_of_permutationSection hgen
    R q hq H (binaryAffineRestrictedRetainedTopMap block P N H)
    (binaryAffineRestrictedRetainedTopMap_injective_of_disjoint
      block P N H hdisjoint)
    (by simpa only [Fintype.card_eq_nat_card] using! block.degrees_ge_two.2)

/-! ## Translation-carried and whole socle -/

end PrimitiveAffineImprimitiveBlockTransfer
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics

end
