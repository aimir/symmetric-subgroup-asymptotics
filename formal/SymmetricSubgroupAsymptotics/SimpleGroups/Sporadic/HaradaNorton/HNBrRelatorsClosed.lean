module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrRemainingRelators
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrRelator0Pilot
import Mathlib.Tactic.IntervalCases
public section
namespace SymmetricSubgroupAsymptotics.HNBrRelatorsClosed
theorem all : ∀ r < 19, HNBrRelatorDefs.relC r = true := by
  intro r hr
  interval_cases r <;> first
    | exact HNBrRelator0Pilot.original_operation
    | exact HNBrRelatorDefs.relC1
    | exact HNBrRelatorDefs.relC2
    | exact HNBrRelatorDefs.relC3
    | exact HNBrRelatorDefs.relC4
    | exact HNBrRelatorDefs.relC5
    | exact HNBrRelatorDefs.relC6
    | exact HNBrRelatorDefs.relC7
    | exact HNBrRelatorDefs.relC8
    | exact HNBrRelatorDefs.relC9
    | exact HNBrRelatorDefs.relC10
    | exact HNBrRelatorDefs.relC11
    | exact HNBrRelatorDefs.relC12
    | exact HNBrRelatorDefs.relC13
    | exact HNBrRelatorDefs.relC14
    | exact HNBrRelatorDefs.relC15
    | exact HNBrRelatorDefs.relC16
    | exact HNBrRelatorDefs.relC17
    | exact HNBrRelatorDefs.relC18
end SymmetricSubgroupAsymptotics.HNBrRelatorsClosed
end
