module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierVaryingAxisRecovery

@[expose] public section

/-!
# Reflection after replacement-kernel recovery

Across a varying carrier word the quotient types cannot be compared before
the retained replacement kernels have been recovered.  This file records the
noncircular order of operations.  Equality of the transported relations first
recovers every replacement kernel.  A local normalizer may then construct the
quotient equivalence and the two commuting quotient squares.  Only after that
construction do we invoke simultaneous carrier naturality and reconstruct the
complete correlated source.

The interface treats proper carriers and quotient-identity carriers uniformly.
A fixed proper carrier ignores the recovered-kernel argument and returns its
already fixed quotient square.  An identity carrier uses the recovered kernel
to identify its normal axis and descends the source-action equivalence to the
two quotient groups.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical

namespace SymmetricSubgroupAsymptotics.BinaryCarrierKernelNaturalizedReflection

open SymmetricSubgroupAsymptotics

variable {ι : Type*} [Finite ι] [DecidableEq ι]
  {U₁ U₂ P₁ P₂ Q₁ Q₂ : ι → Type*}
  [∀ i, Group (U₁ i)] [∀ i, Group (U₂ i)]
  [∀ i, Group (P₁ i)] [∀ i, Group (P₂ i)]
  [∀ i, Group (Q₁ i)] [∀ i, Group (Q₂ i)]

/-- The local datum constructed after the replacement kernels have been
identified.  It contains exactly the quotient equivalence and the two
commuting squares needed by simultaneous carrier naturality. -/
structure QuotientSquare
    {U₁ U₂ P₁ P₂ Q₁ Q₂ : Type*}
    [Group U₁] [Group U₂] [Group P₁] [Group P₂]
    [Group Q₁] [Group Q₂]
    (alpha₁ : U₁ →* Q₁) (alpha₂ : U₂ →* Q₂)
    (beta₁ : P₁ →* Q₁) (beta₂ : P₂ →* Q₂)
    (eU : U₁ ≃* U₂) (eP : P₁ ≃* P₂) where
  quotientEquiv : Q₁ ≃* Q₂
  alpha_intertwine :
    quotientEquiv.toMonoidHom.comp alpha₁ =
      alpha₂.comp eU.toMonoidHom
  beta_intertwine :
    quotientEquiv.toMonoidHom.comp beta₁ =
      beta₂.comp eP.toMonoidHom

/-- A kernel-first local naturalizer.  It is deliberately a function of the
recovered replacement-kernel equality, preventing a dependent quotient from
being chosen before its normal subgroup is known. -/
abbrev KernelNaturalizer
    (alpha₁ : ∀ i, U₁ i →* Q₁ i)
    (alpha₂ : ∀ i, U₂ i →* Q₂ i)
    (beta₁ : ∀ i, P₁ i →* Q₁ i)
    (beta₂ : ∀ i, P₂ i →* Q₂ i)
    (eU : ∀ i, U₁ i ≃* U₂ i)
    (eP : ∀ i, P₁ i ≃* P₂ i) :=
  ∀ i,
    (beta₁ i).ker.map (eP i).toMonoidHom = (beta₂ i).ker →
      QuotientSquare (alpha₁ i) (alpha₂ i)
        (beta₁ i) (beta₂ i) (eU i) (eP i)

namespace QuotientSquare

/-- The source square carries the first quotient kernel exactly onto the
second. -/
theorem alphaKer_map_eq
    {U₁ U₂ P₁ P₂ Q₁ Q₂ : Type*}
    [Group U₁] [Group U₂] [Group P₁] [Group P₂]
    [Group Q₁] [Group Q₂]
    {alpha₁ : U₁ →* Q₁} {alpha₂ : U₂ →* Q₂}
    {beta₁ : P₁ →* Q₁} {beta₂ : P₂ →* Q₂}
    {eU : U₁ ≃* U₂} {eP : P₁ ≃* P₂}
    (S : QuotientSquare alpha₁ alpha₂ beta₁ beta₂ eU eP) :
    alpha₁.ker.map eU.toMonoidHom = alpha₂.ker := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change alpha₂ (eU x) = 1
    have h := DFunLike.congr_fun S.alpha_intertwine x
    change S.quotientEquiv (alpha₁ x) = alpha₂ (eU x) at h
    rw [hx,map_one] at h
    exact h.symm
  · intro hy
    let x : U₁ := eU.symm y
    refine ⟨x,?_,eU.apply_symm_apply y⟩
    change alpha₁ x = 1
    apply S.quotientEquiv.injective
    have h := DFunLike.congr_fun S.alpha_intertwine x
    change S.quotientEquiv (alpha₁ x) = alpha₂ (eU x) at h
    rw [eU.apply_symm_apply,hy] at h
    simpa using! h

/-- A fixed proper carrier supplies its quotient square independently of the
recovered-kernel proof. -/
def refl
    {U P Q : Type*} [Group U] [Group P] [Group Q]
    (alpha : U →* Q) (beta : P →* Q) :
    QuotientSquare alpha alpha beta beta
      (MulEquiv.refl U) (MulEquiv.refl P) := by
  refine
    { quotientEquiv := MulEquiv.refl Q
      alpha_intertwine := ?_
      beta_intertwine := ?_ }
  · rfl
  · rfl

end QuotientSquare

end SymmetricSubgroupAsymptotics.BinaryCarrierKernelNaturalizedReflection

end
