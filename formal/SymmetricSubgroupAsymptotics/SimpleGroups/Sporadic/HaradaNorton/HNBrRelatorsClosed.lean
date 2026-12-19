module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrRelator0Pilot
import Mathlib.Tactic.IntervalCases
public section
namespace SymmetricSubgroupAsymptotics.HNBrRelatorsClosed
theorem all : ∀ r < 19, HNBrRelatorDefs.relC r = true := by
  intro r hr
  interval_cases r <;> exact HNBrRelator0Pilot.original_operation
end SymmetricSubgroupAsymptotics.HNBrRelatorsClosed
end
