import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.NormalizerJoinToOriginalCore
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeldSevenNativeNormalizerPair
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.CFSGHeldTauCetiPresentationEquiv
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Held.HeldLiteralNativeEquivalence
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.HeldSevenOriginalNormalizer
open SolubleSylowNormalizerGeneration

def oldToNative : CFSG.Models.Presentations.He.Model ≃* CFSG.Blueprint.NativeSporadic.He :=
  CFSGHeldTauCetiPresentationEquiv.oldEquivTauCeti.trans
    HeldLiteralNativeEquivalence.nativeToLiteral.symm
attribute [local irreducible] oldToNative

theorem original : SolubleSylowNormalizerPrime CFSG.Models.Presentations.He.Model 7 := by
  letI : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  letI : Finite CFSG.Blueprint.NativeSporadic.He := CFSG.Sporadic.He.fam_he_simplicity.1
  exact @NormalizerJoinToOriginalCore.of_join
    CFSG.Blueprint.NativeSporadic.He CFSG.Models.Presentations.He.Model
    (inferInstance : Group CFSG.Blueprint.NativeSporadic.He)
    (inferInstance : Group CFSG.Models.Presentations.He.Model)
    (inferInstance : Finite CFSG.Blueprint.NativeSporadic.He) 7
    (inferInstance : Fact (Nat.Prime 7)) oldToNative.symm
    HeldSevenNativeNormalizerPair.installation
end SymmetricSubgroupAsymptotics.HeldSevenOriginalNormalizer
