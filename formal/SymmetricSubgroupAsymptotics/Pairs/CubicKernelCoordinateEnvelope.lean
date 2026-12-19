module

public import SymmetricSubgroupAsymptotics.Pairs.CubicKernelNonzeroHead
public import SymmetricSubgroupAsymptotics.Binary.OriginalKernelQuotientChart

@[expose] public section

/-! Actual cubic kernel coordinates yield the B6 envelope in both cases:
a surviving scalar coordinate uses the joint trace count; no scalar
coordinate leaves an actual central binary kernel and the KP cube-map route. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics
namespace CubicKernelCoordinateEnvelope

variable {Q : Type} [Group Q] [Finite Q]
  (top : Q →* CyclicThree) (htop : Function.Surjective top)
  (A : Rep (ZMod 2) CyclicThree) (E : OriginalKernelModuleChart top A)
  (D : CubicBinaryCoordinates A.ρ)

/-- Exact original conjugation expressed in the inverse kernel chart. -/
theorem inverseChart_conjugate (q : Q) (p : top.ker) :
    E.equiv.symm (MulAut.conjNormal q p) =
      Multiplicative.ofAdd (A.ρ (top q) (Multiplicative.toAdd (E.equiv.symm p))) := by
  apply E.equiv.injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  change q*(p : Q)*q⁻¹ = _
  simpa only [ofAdd_toAdd,MulEquiv.apply_symm_apply] using!
    (E.conjugate q (Multiplicative.toAdd (E.equiv.symm p))).symm

include A E in
omit [Finite Q] in
theorem kernel_exponent (p : top.ker) : p^2=1 := by
  apply E.equiv.symm.injective
  rw [map_pow,map_one]
  change (Multiplicative.ofAdd (Multiplicative.toAdd (E.equiv.symm p)))^2=1
  rw [← ofAdd_nsmul,ZModModule.char_nsmul_eq_zero]
  rfl

end CubicKernelCoordinateEnvelope
end SymmetricSubgroupAsymptotics
end
