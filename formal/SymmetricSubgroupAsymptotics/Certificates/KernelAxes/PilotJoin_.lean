module

public import SymmetricSubgroupAsymptotics.Certificates.KernelAxes.PilotJoinData_
section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof000Group : Group Source := BinaryTopSource046.group

namespace PilotJoin000
private theorem old_mem : ∀ a j,
    (charts 0).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 0).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 0).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 0).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 0]
  exact binaryCoordinate_orbit_join_eq (charts 0).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin000

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof001Group : Group Source := BinaryTopSource046.group

namespace PilotJoin001
private theorem old_mem : ∀ a j,
    (charts 1).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 1).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 1).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 1).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 1]
  exact binaryCoordinate_orbit_join_eq (charts 1).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin001

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof002Group : Group Source := BinaryTopSource046.group

namespace PilotJoin002
private theorem old_mem : ∀ a j,
    (charts 2).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 2).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 2).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 2).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 2]
  exact binaryCoordinate_orbit_join_eq (charts 2).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin002

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof003Group : Group Source := BinaryTopSource046.group

namespace PilotJoin003
private theorem old_mem : ∀ a j,
    (charts 3).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 3).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 3).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 3).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 3]
  exact binaryCoordinate_orbit_join_eq (charts 3).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin003

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof004Group : Group Source := BinaryTopSource046.group

namespace PilotJoin004
private theorem old_mem : ∀ a j,
    (charts 4).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 4).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 4).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 4).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 4]
  exact binaryCoordinate_orbit_join_eq (charts 4).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin004

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof005Group : Group Source := BinaryTopSource046.group

namespace PilotJoin005
private theorem old_mem : ∀ a j,
    (charts 5).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 5).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 5).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 5).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 5]
  exact binaryCoordinate_orbit_join_eq (charts 5).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin005

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof006Group : Group Source := BinaryTopSource046.group

namespace PilotJoin006
private theorem old_mem : ∀ a j,
    (charts 6).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 6).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 6).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 6).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 6]
  exact binaryCoordinate_orbit_join_eq (charts 6).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin006

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof007Group : Group Source := BinaryTopSource046.group

namespace PilotJoin007
private theorem old_mem : ∀ a j,
    (charts 7).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 7).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 7).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 7).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 7]
  exact binaryCoordinate_orbit_join_eq (charts 7).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin007

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof008Group : Group Source := BinaryTopSource046.group

namespace PilotJoin008
private theorem old_mem : ∀ a j,
    (charts 8).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 8).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 8).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 8).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 8]
  exact binaryCoordinate_orbit_join_eq (charts 8).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin008

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof009Group : Group Source := BinaryTopSource046.group

namespace PilotJoin009
private theorem old_mem : ∀ a j,
    (charts 9).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 9).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 9).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 9).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 9]
  exact binaryCoordinate_orbit_join_eq (charts 9).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin009

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof010Group : Group Source := BinaryTopSource046.group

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

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof011Group : Group Source := BinaryTopSource046.group

namespace PilotJoin011
private theorem old_mem : ∀ a j,
    (charts 11).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 11).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 11).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 11).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 11]
  exact binaryCoordinate_orbit_join_eq (charts 11).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin011

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof012Group : Group Source := BinaryTopSource046.group

namespace PilotJoin012
private theorem old_mem : ∀ a j,
    (charts 12).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 12).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 12).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 12).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 12]
  exact binaryCoordinate_orbit_join_eq (charts 12).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin012

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof013Group : Group Source := BinaryTopSource046.group

namespace PilotJoin013
private theorem old_mem : ∀ a j,
    (charts 13).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 13).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 13).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 13).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 13]
  exact binaryCoordinate_orbit_join_eq (charts 13).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin013

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof014Group : Group Source := BinaryTopSource046.group

namespace PilotJoin014
private theorem old_mem : ∀ a j,
    (charts 14).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 14).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 14).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 14).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 14]
  exact binaryCoordinate_orbit_join_eq (charts 14).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin014

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof015Group : Group Source := BinaryTopSource046.group

namespace PilotJoin015
private theorem old_mem : ∀ a j,
    (charts 15).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 15).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 15).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 15).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 15]
  exact binaryCoordinate_orbit_join_eq (charts 15).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin015

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof016Group : Group Source := BinaryTopSource046.group

namespace PilotJoin016
private theorem old_mem : ∀ a j,
    (charts 16).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 16).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 16).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 16).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 16]
  exact binaryCoordinate_orbit_join_eq (charts 16).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin016

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof017Group : Group Source := BinaryTopSource046.group

namespace PilotJoin017
private theorem old_mem : ∀ a j,
    (charts 17).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 17).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 17).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 17).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 17]
  exact binaryCoordinate_orbit_join_eq (charts 17).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin017

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotJoinProof018Group : Group Source := BinaryTopSource046.group

namespace PilotJoin018
private theorem old_mem : ∀ a j,
    (charts 18).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 18).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 18).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 18).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 18]
  exact binaryCoordinate_orbit_join_eq (charts 18).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin018

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof000Group : Group Source := BinaryTopSource056.group

namespace PilotJoin000
private theorem old_mem : ∀ a j,
    (charts 0).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 0).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 0).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 0).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 0]
  exact binaryCoordinate_orbit_join_eq (charts 0).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin000

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof001Group : Group Source := BinaryTopSource056.group

namespace PilotJoin001
private theorem old_mem : ∀ a j,
    (charts 1).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 1).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 1).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 1).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 1]
  exact binaryCoordinate_orbit_join_eq (charts 1).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin001

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof002Group : Group Source := BinaryTopSource056.group

namespace PilotJoin002
private theorem old_mem : ∀ a j,
    (charts 2).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 2).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 2).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 2).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 2]
  exact binaryCoordinate_orbit_join_eq (charts 2).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin002

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof003Group : Group Source := BinaryTopSource056.group

namespace PilotJoin003
private theorem old_mem : ∀ a j,
    (charts 3).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 3).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 3).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 3).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 3]
  exact binaryCoordinate_orbit_join_eq (charts 3).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin003

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof004Group : Group Source := BinaryTopSource056.group

namespace PilotJoin004
private theorem old_mem : ∀ a j,
    (charts 4).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 4).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 4).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 4).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 4]
  exact binaryCoordinate_orbit_join_eq (charts 4).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin004

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof005Group : Group Source := BinaryTopSource056.group

namespace PilotJoin005
private theorem old_mem : ∀ a j,
    (charts 5).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 5).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 5).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 5).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 5]
  exact binaryCoordinate_orbit_join_eq (charts 5).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin005

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof006Group : Group Source := BinaryTopSource056.group

namespace PilotJoin006
private theorem old_mem : ∀ a j,
    (charts 6).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 6).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 6).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 6).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 6]
  exact binaryCoordinate_orbit_join_eq (charts 6).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin006

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof007Group : Group Source := BinaryTopSource056.group

namespace PilotJoin007
private theorem old_mem : ∀ a j,
    (charts 7).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 7).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 7).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 7).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 7]
  exact binaryCoordinate_orbit_join_eq (charts 7).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin007

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof008Group : Group Source := BinaryTopSource056.group

namespace PilotJoin008
private theorem old_mem : ∀ a j,
    (charts 8).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 8).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 8).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 8).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 8]
  exact binaryCoordinate_orbit_join_eq (charts 8).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin008

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof009Group : Group Source := BinaryTopSource056.group

namespace PilotJoin009
private theorem old_mem : ∀ a j,
    (charts 9).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 9).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 9).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 9).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 9]
  exact binaryCoordinate_orbit_join_eq (charts 9).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin009

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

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

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof011Group : Group Source := BinaryTopSource056.group

namespace PilotJoin011
private theorem old_mem : ∀ a j,
    (charts 11).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 11).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 11).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 11).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 11]
  exact binaryCoordinate_orbit_join_eq (charts 11).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin011

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof012Group : Group Source := BinaryTopSource056.group

namespace PilotJoin012
private theorem old_mem : ∀ a j,
    (charts 12).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 12).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 12).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 12).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 12]
  exact binaryCoordinate_orbit_join_eq (charts 12).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin012

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof013Group : Group Source := BinaryTopSource056.group

namespace PilotJoin013
private theorem old_mem : ∀ a j,
    (charts 13).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 13).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 13).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 13).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 13]
  exact binaryCoordinate_orbit_join_eq (charts 13).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin013

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof014Group : Group Source := BinaryTopSource056.group

namespace PilotJoin014
private theorem old_mem : ∀ a j,
    (charts 14).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 14).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 14).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 14).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 14]
  exact binaryCoordinate_orbit_join_eq (charts 14).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin014

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof015Group : Group Source := BinaryTopSource056.group

namespace PilotJoin015
private theorem old_mem : ∀ a j,
    (charts 15).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 15).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 15).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 15).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 15]
  exact binaryCoordinate_orbit_join_eq (charts 15).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin015

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end

section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes097
local instance pilotJoinProof016Group : Group Source := BinaryTopSource056.group

namespace PilotJoin016
private theorem old_mem : ∀ a j,
    (charts 16).2.inclusion (Pi.single j 1)∈(charts (child a)).2.space := by decide +kernel
private theorem point_mem : ∀ a,
    kernelChart.inclusion a∈(charts (child a)).2.space := by decide +kernel
private theorem generated : ∀ a j,
    (charts (child a)).2.inclusion (Pi.single j 1)=
      (charts 16).2.inclusion (old a j)+
      ((orbit a j).map (fun g => action g (kernelChart.inclusion a))).sum := by
  simp only [action_numeric]
  decide +kernel
theorem le_kernel_basis : ∀ j,
    (charts 16).2.inclusion (Pi.single j 1)∈kernelChart.space := by decide +kernel

theorem child_eq (a : Fin 6 → ZMod 2) :
    (states (child a)).toSubmodule=(states 16).toSubmodule⊔
      binaryOrbitSpan (k := ZMod 2) action (kernelChart.inclusion a) := by
  rw [states_space (child a),states_space 16]
  exact binaryCoordinate_orbit_join_eq (charts 16).2 (charts (child a)).2
    action (states (child a)) (states_space (child a)) (kernelChart.inclusion a)
    (old_mem a) (point_mem a) (old a) (orbit a) (generated a)
end PilotJoin016

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end
