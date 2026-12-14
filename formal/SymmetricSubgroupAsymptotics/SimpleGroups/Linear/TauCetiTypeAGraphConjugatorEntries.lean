module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GraphAutomorphism
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GraphAutomorphism

/-! An upstream-only export of the literal signed reversal coefficients.
Private sign data are inspected only inside this new-style module; all
legacy SSA comparisons subsequently use the public coefficient equation. -/
public section
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.TauCetiTypeAGraphConjugatorEntries
open Matrix TauCeti

theorem conjugator_apply (r : ℕ) (F : Type) [CommRing F]
    (i j : Fin (r+1)) :
    (typeAGraphConjugator r F : Matrix (Fin (r+1)) (Fin (r+1)) F) i j =
      if i.rev=j then (-1 : F)^i.val else 0 := by
  rw [typeAGraphConjugator, coe_mul_permutationGL_apply, diagGL_apply]
  change (if i=j.rev then (((-1 : Fˣ)^i.val : Fˣ) : F) else 0) = _
  simp only [Fin.rev_eq_iff, Units.val_pow_eq_pow_val]
  rfl

end SymmetricSubgroupAsymptotics.TauCetiTypeAGraphConjugatorEntries
