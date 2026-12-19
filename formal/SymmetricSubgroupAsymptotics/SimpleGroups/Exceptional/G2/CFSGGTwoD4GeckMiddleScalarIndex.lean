import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoD4GeckMiddleScalarSourceIndex
import SymmetricSubgroupAsymptotics.SimpleGroups.Exceptional.G2.CFSGGTwoD4GeckMiddlePairingIndex

/-! The coupled scalar-centre index bound acts on the same original G2
central quotient. Every normalizer element is a genuine generated source
element; original simplicity supplies only a moved coset. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGGTwoD4GeckMiddleScalarIndex
open CFSG.Models.Chevalley PrimitiveSocleRawStructure
open CFSGGTwoD4GeckOriginalProjection CFSGGTwoD4GeckMiddlePairingIndex
open CFSGGTwoD4GeckMiddleSourceNormalizer CFSGGTwoD4GeckMiddleScalarSourceIndex
open CFSGGTwoD4GeckMiddleCentralExtensionData
variable (K : Type) [Field K] [Finite K]
local instance : DecidableEq (CFSGNormTwoRootPairing.Roots (CartanMatrix.D 4)) := Classical.decEq _
local instance [IsSimpleGroup (Projective CartanMatrix.G₂ K)] : Finite (Projective CartanMatrix.G₂ K) :=
  Finite.of_surjective (generatedToOriginal K) (generatedToOriginal_surjective K)

def sourceToOriginal [IsSimpleGroup (Projective CartanMatrix.G₂ K)] :
    sourceNormalizer K →* Projective CartanMatrix.G₂ K :=
  (generatedToOriginal K).comp (Subgroup.inclusion inf_le_right)

theorem source_highest_eq_central [IsSimpleGroup (Projective CartanMatrix.G₂ K)] :
    sourceToOriginal K (highestElement K) =
      originalMiddle K (central K (Multiplicative.ofAdd (1 : K))) := by
  apply congrArg (generatedToOriginal K)
  apply Subtype.ext
  rfl

end SymmetricSubgroupAsymptotics.CFSGGTwoD4GeckMiddleScalarIndex
