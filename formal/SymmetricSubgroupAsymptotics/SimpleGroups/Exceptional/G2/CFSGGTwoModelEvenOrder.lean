module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoImageWeylWitness
public import SymmetricSubgroupAsymptotics.SimpleGroups.CFSGSimpleProjectiveDescent

@[expose] public section

/-! Even order for the original simple pinned G₂ projective model.
The comparison is only with its actual image modulo that image's centre;
no recognition or natural-representation faithfulness is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGGTwoSerreMatrices
open CFSG.Models.Chevalley

 def modelToNaturalImage (K : Type) [Field K] : Model CartanMatrix.G₂ K→*naturalActionImage K where
  toFun g := ⟨foldedImageRepresentation K g,by
    change foldedImageRepresentation K g∈(naturalImageAction K).range
    rw [←action_ranges_eq K]
    exact ⟨g,rfl⟩⟩
  map_one' := Subtype.ext (map_one (foldedImageRepresentation K))
  map_mul' g h := Subtype.ext (map_mul (foldedImageRepresentation K) g h)

 theorem modelToNaturalImage_surjective (K : Type) [Field K] :
    Function.Surjective (modelToNaturalImage K) := by
  rintro ⟨g,hg⟩
  have h : g∈(foldedImageRepresentation K).range := by
    rw [action_ranges_eq]
    exact hg
  obtain ⟨x,hx⟩ := h
  exact ⟨x,Subtype.ext hx⟩

end SymmetricSubgroupAsymptotics.CFSGGTwoSerreMatrices
