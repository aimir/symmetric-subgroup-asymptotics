module

public import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7SmallAdditiveTemplate

@[expose] public section

/-!
# Weighted sources: `Non2PreE7SmallAdditiveTemplate`

The weighted large residual sector adds methods to some types of `Non2PreE7SmallAdditiveTemplate`. This file
names those types inside the weighted namespace (`abbrev`), so that a method call on a
value of such a type finds the weighted method. Every other declaration is used from
`Non2PreE7SmallAdditiveTemplate`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open scoped Classical
open scoped commutatorElement
namespace SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
namespace DerivedCyclicDual
open _root_.SymmetricSubgroupAsymptotics.DerivedCyclicDual
variable {Q : Type*} [Group Q] {p : ℕ} (D : DerivedCyclicDual Q p)
  {J : Type*} [Group J]
end DerivedCyclicDual
namespace Non2UnipotentPrefixFiniteMenu
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu hiding PreE7SmallAdditiveData
namespace PreE7SmallAxisCertificate
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7SmallAxisCertificate
variable {w : ℕ} {U : Subgroup (Equiv.Perm (Fin w))}
  {N : {N : Subgroup U // N.Normal}} {R : Type} [Group R] {θ : ℝ}
end PreE7SmallAxisCertificate
/-- The old type `PreE7SmallAdditiveData`. Its weighted methods live in this namespace. -/
abbrev PreE7SmallAdditiveData := @_root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7SmallAdditiveData

namespace PreE7SmallAdditiveData
open _root_.SymmetricSubgroupAsymptotics.Non2UnipotentPrefixFiniteMenu.PreE7SmallAdditiveData
variable {w : ℕ} {i : PreE7NonPairActionClass w} (D : PreE7SmallAdditiveData w i)
end PreE7SmallAdditiveData
end Non2UnipotentPrefixFiniteMenu
end SymmetricSubgroupAsymptotics.OrderMoments.LargeSources
