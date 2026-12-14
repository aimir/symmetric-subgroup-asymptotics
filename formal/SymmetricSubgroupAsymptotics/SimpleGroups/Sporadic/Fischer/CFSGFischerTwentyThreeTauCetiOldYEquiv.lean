import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Fischer.Fi23ActualDerivedCenterComparison
import SymmetricSubgroupAsymptotics.SimpleGroups.OldYNumericRelabel
import SymmetricSubgroupAsymptotics.GroupTheory.DerivedCenterSandwichEquivalence
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGFischerTwentyThreeTauCetiOldYEquiv
local notation "P" => TauCeti.Sporadic.fi23Presentation

/-- Source simplicity and noncommutativity are inherited from the SAME classified
finite nonabelian simple group. No property of OLD Fischer23 is assumed. -/
def actualEquivOld [IsSimpleGroup (P).Group] (hn : ¬IsMulCommutative (P).Group) :
    (P).Group ≃* CFSG.Models.Fischer23 :=
  (Fi23ActualDerivedCenterComparison.actualEquivNumericDerivedSection hn).trans
    (DerivedCenterSandwichEquivalence.congr OldY432NumericRelabel.equiv)
end SymmetricSubgroupAsymptotics.CFSGFischerTwentyThreeTauCetiOldYEquiv
