module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.TwistedD.CFSGTwistedDDerivedPairedRoots
public import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDCenterCardinality
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCentralCocyclePGroup
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public section

/-! The WHOLE natural preimage of the original Derived action image is
literally fixed. The central cocycle kills commutators and is trivial on
the actual central kernel; no arbitrary projective fixed lift is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGTwistedDDerivedFixed
open CFSGOrthogonalDSerreMatrices CFSGTwistedDFixedA2 CFSGSerreOrdinaryTwists
open CFSGTwistedDFixedCentralCocycle CFSGTwistedDNaturalFieldTwist
open CFSGTwistedDDerivedPairedRoots

private theorem rank_ge_four (s : ℕ) : 4 ≤ s + 4 := by omega

theorem derived_preimage_le_fixed_preimage (s : ℕ) (q : CFSG.PrimePower) :
    naturalDerivedPreimage s q ≤ naturalFixedPreimage s q := by
  intro u hu
  obtain ⟨g, hg⟩ := hu
  exact ⟨g.val, hg⟩

theorem image_mem_commutator (s : ℕ) (q : CFSG.PrimePower)
    (u : naturalDerivedPreimage s q) :
    CFSGTwistedDFixedCentralCocycle.preimageToImage s q
        ⟨u.val, derived_preimage_le_fixed_preimage s q u.property⟩ ∈
      commutator (CFSGTwistedDFixedCentralCocycle.fixedImageAction s q).range := by
  let μ := CFSGTwistedDFixedCentralCocycle.fixedImageAction s q
  let η := μ.rangeRestrict
  have hmap : (commutator (Fixed s q)).map η = commutator μ.range := by
    simp only [commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective η μ.rangeRestrict_surjective]
  obtain ⟨g, hg⟩ := u.property
  have hm : η g.val ∈ commutator μ.range := by
    rw [← hmap]
    exact ⟨g.val, g.property, rfl⟩
  have he : CFSGTwistedDFixedCentralCocycle.preimageToImage s q
      ⟨u.val, derived_preimage_le_fixed_preimage s q u.property⟩ = η g.val := by
    apply Subtype.ext
    exact hg.symm
  exact he.symm ▸ hm

end SymmetricSubgroupAsymptotics.CFSGTwistedDDerivedFixed
