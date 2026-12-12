import SymmetricSubgroupAsymptotics.S8Seed5LowModels

/-! One actual low-row equality certified by ordinary words in both
directions. No cardinality or catalogue correspondence is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.S8Seed5LowNormalizer1
open S8Seed5LeftCosets S8Seed5LowModels

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj S8Seed5NormalizerRoots.normalizer)
    (generators 1) (generators 2) where
  forward := {
    words := ![(.mul (.inv (.generator 0)) (.inv (.generator 1))), (.generator 1), (.inv (.generator 2))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }
  backward := {
    words := ![(.mul (.inv (.generator 0)) (.generator 2)), (.generator 1), (.inv (.generator 2))]
    equations := by
      intro j
      fin_cases j <;> apply Equiv.ext <;> intro x <;> revert x <;> decide +kernel }

theorem normalizer_image : MulAut.conj S8Seed5NormalizerRoots.normalizer • rows 1 = rows 2 := by
  change (rows 1).map (MulAut.conj S8Seed5NormalizerRoots.normalizer).toMonoidHom = rows 2
  exact certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.S8Seed5LowNormalizer1
end
