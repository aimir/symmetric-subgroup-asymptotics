module

public import CFSG.Sporadic.J3
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.J3CoverA6
public import CFSG.Sporadic.Bridge.J3Surj

public section
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.JankoThreeNativeLocalData

/-- The normalizer of a Sylow 3-subgroup of AxiomMath's native J3 is a soluble maximal subgroup.

The upstream J3 bridge is stated on `NativeSporadic.Carrier .J3`, exactly as in AxiomMath's
`CFSG.AGLEmbedding.kFactJ3Sylow`. Stated on `NativeSporadic.J3` (the units of the seed monoid)
the bridge carries the direct `Units` multiplication, and comparing it with the multiplication
`sylow_check` derives from the group instance exceeded the recursion limit, also in a module. -/
theorem local_data (P : Sylow 3 CFSG.Blueprint.NativeSporadic.J3) :
    IsCoatom (Subgroup.normalizer (P : Set CFSG.Blueprint.NativeSporadic.J3)) ∧
      Group.IsSolvable (Subgroup.normalizer (P : Set CFSG.Blueprint.NativeSporadic.J3)) := by
  letI : Finite CFSG.Blueprint.NativeSporadic.J3 := CFSG.Sporadic.J3.fam_j3_simplicity.1
  letI : IsSimpleGroup CFSG.Blueprint.NativeSporadic.J3 := CFSG.Sporadic.J3.isSimpleGroup_J3
  obtain ⟨b⟩ : Nonempty (CFSG.Blueprint.NativeSporadic.Carrier .J3 ≃*
      (TauCeti.CFSGIndex.sporadic .J3).Group) := CFSG.Sporadic.Bridge.J3.nonempty_mulEquiv
  obtain ⟨H, t₁, t₂, s, Z, w₁, w₂, hP, hH, D⟩ :=
    CFSG.AGLEmbedding.KFactProofs.J3Sylow.sylow_check CFSG.Blueprint.NativeSporadic.J3
      ⟨b⟩ inferInstance CFSG.Sporadic.J3.card_J3 P
  have hn := D.normalizer_eq hH
  rw [hP] at hn
  have hF := D.facts hH
  rw [hP] at hF
  exact ⟨hn.symm ▸ hH,
    CFSG.AGLEmbedding.isSolvable_normalizer_of_facts P.isPGroup' hF⟩

end SymmetricSubgroupAsymptotics.JankoThreeNativeLocalData
