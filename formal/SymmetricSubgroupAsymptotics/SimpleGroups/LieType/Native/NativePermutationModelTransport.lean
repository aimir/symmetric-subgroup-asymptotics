module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.FinitePermutationSmallOuterIndexPacket
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms

@[expose] public section

/-! Abstract permutation-model transport for concrete native consumers.
Representation projections and outer-cardinality invariance are elaborated
before any literal native matrix data are supplied. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativePermutationModelTransport

open PrimitiveSocleRawStructure

variable {G : Type} [Group G] {d : ℕ}

def representation (P : Subgroup (Equiv.Perm (Fin d))) (e : G ≃* P) :
    G →* Equiv.Perm (Fin d) :=
  P.subtype.comp e.toMonoidHom

theorem representation_injective (P : Subgroup (Equiv.Perm (Fin d))) (e : G ≃* P) :
    Function.Injective (representation P e) :=
  Subtype.val_injective.comp e.injective

theorem outer_card_eq (P : Subgroup (Equiv.Perm (Fin d))) (e : G ≃* P)
    (c : ℕ) (hc : Nat.card (Outer P) = c) : Nat.card (Outer G) = c :=
  (CFSGReduction.outer_card_congr e).trans hc

/-- Convert the two literal names for the same outer-automorphism quotient
while the group is abstract, before specializing to a large concrete model. -/
theorem outer_card_from_upstream (H : Type) [Group H] (c : ℕ)
    (hc : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer H) = c) :
    Nat.card (Outer H) = c := hc

theorem outer_card_eq_from_upstream (P : Subgroup (Equiv.Perm (Fin d))) (e : G ≃* P)
    (c : ℕ)
    (hc : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer P) = c) :
    Nat.card (Outer G) = c :=
  outer_card_eq P e c (outer_card_from_upstream P c hc)

/-- Keep the model and its already-proved properties together, so concrete
specialization does not ask elaboration to normalize the model equivalence. -/
structure ModelPacket (G : Type) [Group G] (d c : ℕ) where
  rho : G →* Equiv.Perm (Fin d)
  injective : Function.Injective rho
  outer_card : Nat.card (Outer G) = c

def modelPacket (P : Subgroup (Equiv.Perm (Fin d))) (e : G ≃* P)
    (c : ℕ)
    (hc : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer P) = c) :
    ModelPacket G d c where
  rho := representation P e
  injective := representation_injective P e
  outer_card := outer_card_eq_from_upstream P e c hc

theorem least_index_le_degree [Finite G] [Nontrivial G]
    (P : Subgroup (Equiv.Perm (Fin d))) (e : G ≃* P)
    (ell : ℕ) (hell : LeastProperIndex G ell) : ell ≤ d :=
  FinitePermutationSmallOuterIndexPacket.least_index_le_degree
    (representation P e) (representation_injective P e) ell hell

theorem sufficient_index [Finite G] [Nontrivial G]
    (P : Subgroup (Equiv.Perm (Fin d))) (e : G ≃* P)
    (hsquare : d ^ 2 < Nat.card G) (houter : Nat.card (Outer P) ≤ 2)
    (ell : ℕ) (hell : LeastProperIndex G ell) :
    ell ^ 2 < Nat.card G ∧ SufficientOuterOrderBudget ell (Nat.card (Outer G)) :=
  FinitePermutationSmallOuterIndexPacket.sufficient_index
    (representation P e) (representation_injective P e) hsquare
    ((CFSGReduction.outer_card_congr e).trans_le houter) ell hell

end SymmetricSubgroupAsymptotics.NativePermutationModelTransport
