module

public import SymmetricSubgroupAsymptotics.GeneratedKernelAxes.PilotJoinData097_010

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof010Group : Group Source := BinaryTopSource056.group

namespace PilotJoin010
private theorem old_mem : ∀ a j,
    (charts 10).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 10).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 10).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 10).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 10]
  exact binaryCoordinate_orbit_join_eq (charts 10).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin010

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097
