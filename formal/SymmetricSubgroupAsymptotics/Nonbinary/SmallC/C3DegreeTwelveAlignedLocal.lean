module

public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3PrimeBaseAlignedLocal
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C1BinaryNineRegularTop
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C1DegreeNineSourcePatternFusion
public import SymmetricSubgroupAsymptotics.Nonbinary.Ternary.TernaryHighOwnerCapacity

@[expose] public section

/-!
# Degree-twelve rows on aligned high-C3 cells

An aligned degree-twelve cell retains the literal high normal pair on its
selected action.  Rerunning the top geometry on that action gives either the
three-by-four prime-base block system or the four-by-three binary-nine block
system.  The first feeds the prime-base row.  The second feeds the mixed
binary-nine row: its regular section embedding comes from the literal Klein
coordinates, and its source pattern is the exact one-`C3`, no-natural-`A4`
pattern retained by the cell predicate itself.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

/-- Every complete source accepted by a high-C3 first-owner cell of width
other than three has the exact degree-nine source pattern. -/
theorem c3HighFirstOwnerPredicate_sourcePattern
    (j : C3HighFirstOwnerIndex) (hdegree : c3HighFirstOwnerWidth j ≠ 3) (b : ℕ)
    (N : {N : Subgroup (c3HighFirstOwnerAction j) // N.Normal})
    (J : Subgroup (Equiv.Perm (Fin b)))
    (β : GroupEpimorphism J (c3HighFirstOwnerAction j ⧸ N.1))
    (hP : c3HighFirstOwnerPredicate j b (fusionFullGoursatEncode N J β).1) :
    C1DegreeNineSourcePattern J := by
  letI : MulAction.IsPretransitive (c3HighFirstOwnerAction j)
      (Fin (c3HighFirstOwnerWidth j)) :=
    Non2TransitiveActionClass.representative_pretransitive j.2.2
  have htrans : ∀ x y : Fin (c3HighFirstOwnerWidth j),
      ∃ u : c3HighFirstOwnerAction j, (u : Equiv.Perm (Fin (c3HighFirstOwnerWidth j))) x = y :=
    fun x y => MulAction.exists_smul_eq (c3HighFirstOwnerAction j) x y
  have hlocal : ordinaryFirstOwnerLocalPredicate (c3HighFirstOwnerAction j)
      (c3PatternStructuralBranchMenu (c3HighFirstOwnerWidth j + b)) j.2.1
      (fusionFullGoursatEncode N J β).1 := hP
  have h := C1DegreeNineSourcePattern.fusionSource_fin (c3HighFirstOwnerAction j) htrans
    hdegree _ (fusionQuotientGraph_full (QuotientGroup.mk' N.1) J β.1 β.2) hlocal.2.1.2
  rwa [fusionQuotientGraph_complement _ (QuotientGroup.mk'_surjective N.1)] at h

end SymmetricSubgroupAsymptotics

end
