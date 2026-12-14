module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Triality.CFSGTrialityGeckPreimageOppositeAlignment
public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.Triality.CFSGTrialityGeckOriginalRootFamily

@[expose] public section

/-! The SAME derived-image preimage surjects onto the ORIGINAL simple
triality model and is injective on its actual positive Sylow. This is
the precise cover needed for opposite-pair alignment descent. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGTrialityGeckOriginalPreimageProjection
open CFSGTrialityGeckDerivedSylowNormalizer CFSGTrialityGeckFixedPositiveImageSylow
open CFSGTrialityGeckOriginalIndexSquare CFSGTrialityGeckOriginalRootFamily

local instance (q : CFSG.PrimePower) : Finite (DerivedImage q) :=
  Finite.of_surjective (preimageToImage q) (preimageToImage_surjective q)

private theorem injective_cover_comp {G H J : Type*} [Group G] [Group H] [Group J]
    (f : G→*H) (g : H→*J) (P : Subgroup G) (Q : Subgroup H)
    (hf : Function.Injective (f.comp P.subtype)) (hPQ : P.map f≤Q)
    (hg : Function.Injective (g.comp Q.subtype)) :
    Function.Injective ((g.comp f).comp P.subtype) := by
  intro x y he
  apply hf
  have hx : f x.val∈Q := hPQ ⟨x.val,x.property,rfl⟩
  have hy : f y.val∈Q := hPQ ⟨y.val,y.property,rfl⟩
  have hh : (⟨f x.val,hx⟩ : Q)=⟨f y.val,hy⟩ := hg he
  exact congrArg Subtype.val hh

def originalPreimageProjection (q : CFSG.PrimePower)
    [IsSimpleGroup (CFSG.Models.TrialityD4 q)] :
    naturalDerivedPreimage q→*CFSG.Models.TrialityD4 q :=
  (originalProjection q).comp (preimageToImage q)

theorem originalPreimageProjection_surjective (q : CFSG.PrimePower)
    [IsSimpleGroup (CFSG.Models.TrialityD4 q)] : Function.Surjective (originalPreimageProjection q) :=
  (originalProjection_surjective q).comp (preimageToImage_surjective q)

theorem originalPreimageProjection_positive_injective (q : CFSG.PrimePower)
    [IsSimpleGroup (CFSG.Models.TrialityD4 q)] :
    Function.Injective ((originalPreimageProjection q).comp
      (preimageSylow q : Subgroup (naturalDerivedPreimage q)).subtype) := by
  apply injective_cover_comp (preimageToImage q) (originalProjection q)
    (preimageSylow q).toSubgroup
    (imagePositiveSylow q).toSubgroup (preimage_sylow_action_injective q)
    ?_ (originalProjection_sylow_injective q)
  exact le_of_eq (Sylow.coe_mapSurjective (preimageToImage_surjective q) (preimageSylow q)).symm

theorem originalPreimageProjection_positive_image (q : CFSG.PrimePower)
    [IsSimpleGroup (CFSG.Models.TrialityD4 q)] :
    (preimageSylow q : Subgroup (naturalDerivedPreimage q)).map (originalPreimageProjection q)=
      (originalSylow q : Subgroup (CFSG.Models.TrialityD4 q)) := by
  have h1 := Sylow.coe_mapSurjective (preimageToImage_surjective q) (preimageSylow q)
  have h2 := Sylow.coe_mapSurjective (originalProjection_surjective q) (imagePositiveSylow q)
  exact (Subgroup.map_map _ (originalProjection q) (preimageToImage q)).symm.trans
    ((congrArg (Subgroup.map (originalProjection q)) h1.symm).trans h2.symm)

end SymmetricSubgroupAsymptotics.CFSGTrialityGeckOriginalPreimageProjection
