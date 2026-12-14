module

public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.FinitePermutationSmallOuterIndexPacket
public import SymmetricSubgroupAsymptotics.SimpleGroups.PrimePeriodSimpleQuotientIndex
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGSimpleIndexTransport
public import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.Native.NativePermutationModelTransport
public import CFSG.Sporadic.Schreier.RuIso
public import CFSG.Sporadic.Schreier.RuAutInner

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace SymmetricSubgroupAsymptotics.NativeRuNumerical
open PrimitiveSocleRawStructure CFSG.Sporadic.RuSchreier
abbrev M := CFSG.Blueprint.NativeSporadic.Ru
local instance : Finite M := CFSG.Sporadic.Ru.fam_ru_simplicity.1
local instance : IsSimpleGroup M := CFSG.Sporadic.Ru.fam_ru_simplicity.2.2

def modelPacket : NativePermutationModelTransport.ModelPacket M 4060 1 :=
  @NativePermutationModelTransport.modelPacket M (inferInstance : Group M) 4060 ruP ruEquivP
    1 card_outer_ruP

def rho : M →* Equiv.Perm (Fin 4060) := modelPacket.rho

theorem rho_injective : Function.Injective rho := modelPacket.injective

theorem least_index_le_4060 (ell : ℕ) (hell : LeastProperIndex M ell) : ell ≤ 4060 :=
  FinitePermutationSmallOuterIndexPacket.least_index_le_degree rho rho_injective ell hell

theorem outer_card_eq_one : Nat.card (Outer M) = 1 := modelPacket.outer_card

theorem least_index_ge_twentyNine (ell : ℕ) (hell : LeastProperIndex M ell) : 29 ≤ ell := by
  have hd : 29 ∣ Nat.card M := by rw [CFSG.Sporadic.Ru.card_Ru]; decide
  obtain ⟨H,hH,he⟩ := hell.1
  simpa only [he] using! PrimePeriodSimpleQuotientIndex.prime_le_proper_index
    29 (by decide) hd H hH

theorem sufficient_index (ell : ℕ) (hell : LeastProperIndex M ell) :
    ell ^ 2 < Nat.card M ∧ SufficientOuterOrderBudget ell (Nat.card (Outer M)) := by
  apply FinitePermutationSmallOuterIndexPacket.sufficient_index rho rho_injective
  · rw [CFSG.Sporadic.Ru.card_Ru]
    decide
  · rw [outer_card_eq_one]
    decide
  · exact hell
end SymmetricSubgroupAsymptotics.NativeRuNumerical
