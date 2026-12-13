import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoOriginalNaturalEquivalence
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoD4Inclusion
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoInvariantAxis
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDElementaryCenter
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.D.CFSGOrthogonalDBinaryElements

/-! The natural folded G2 subgroup survives the FULL D4 central quotient
injectively. The proof uses scalar central matrices and the actual fixed
axis; it does not assume simplicity of the original G2 model. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiGTwoNaturalD4ProjectiveInjection
open CFSG.Models.Chevalley CFSGGTwoSerreMatrices CFSGGTwoD4Inclusion
open CFSGGTwoInvariantAxis CFSGGTwoD4RootFactorization
open CFSGOrthogonalDBinaryElements
variable (K : Type) [Field K]

def naturalIntoProjective : naturalGroup K →*
    CFSGOrthogonalDSerreMatrices.elementaryProjective K 4 :=
  (QuotientGroup.mk' (Subgroup.center
    (CFSGOrthogonalDSerreMatrices.elementaryRootGroup K 4))).comp (naturalIntoD4 K)

theorem naturalIntoProjective_injective : Function.Injective (naturalIntoProjective K) := by
  apply (injective_iff_map_eq_one (naturalIntoProjective K)).mpr
  intro g hg
  have hz : naturalIntoD4 K g ∈ Subgroup.center
      (CFSGOrthogonalDSerreMatrices.elementaryRootGroup K 4) :=
    (QuotientGroup.eq_one_iff _).mp hg
  obtain ⟨c, hc⟩ :=
    (CFSGOrthogonalDSerreMatrices.elementaryRootGroup_center_iff_scalar K 2
      (naturalIntoD4 K g)).mp hz
  have hc1 : c = 1 := scalar_eq_one_of_mem_natural K g c hc
  apply Subtype.ext
  apply Units.ext
  change (g.val : Mat K) = 1
  change (g.val : Mat K) = c • (1 : Mat K) at hc
  simpa only [hc1, one_smul] using hc

theorem naturalIntoD4_root (neg : Bool) (i : Fin 2) (c : K) :
    naturalIntoD4 K (naturalRoot K neg i c) =
      if i = 0 then
        if neg then rootElement K 4 true 3 c * rootElement K 4 true 2 c * rootElement K 4 true 0 c
        else rootElement K 4 false 0 c * rootElement K 4 false 2 c * rootElement K 4 false 3 c
      else rootElement K 4 neg 1 c := by
  apply Subtype.ext
  fin_cases i <;> cases neg
  · exact positive_outer_factor K c
  · exact negative_outer_factor K c
  · exact positive_central_factor K c
  · exact negative_central_factor K c

def sourceIntoProjective : Model CartanMatrix.G₂ K →*
    CFSGOrthogonalDSerreMatrices.elementaryProjective K 4 :=
  (naturalIntoProjective K).comp
    (CFSGGTwoOriginalNaturalEquivalence.modelEquivNatural K).toMonoidHom

theorem sourceIntoProjective_injective : Function.Injective (sourceIntoProjective K) :=
  (naturalIntoProjective_injective K).comp
    (CFSGGTwoOriginalNaturalEquivalence.modelEquivNatural K).injective

end SymmetricSubgroupAsymptotics.TauCetiGTwoNaturalD4ProjectiveInjection
