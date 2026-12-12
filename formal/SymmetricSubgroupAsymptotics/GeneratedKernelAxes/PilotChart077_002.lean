module

public import SymmetricSubgroupAsymptotics.GeneratedKernelAxes.PilotBase077

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotChart002Group : Group Source := BinaryTopSource046.group

def chart2 : BinaryCoordinateSpace 8 2 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0] else #[1,0]) else (if i.val < 3 then #[1,0] else #[1,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1] else #[0,1]) else (if i.val < 7 then #[0,1] else #[0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 1 then 3 else 7))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive2 : ∀ i j,
    action (generators i) (chart2.inclusion (Pi.single j 1))∈chart2.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative2 : ∀ i j,
    action (generators i)⁻¹ (chart2.inclusion (Pi.single j 1))∈chart2.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state2 : Subrepresentation action :=
  chart2.subrepresentationOfGenerators action generators generators_full positive2 negative2

end SymmetricSubgroupAsymptotics.BinaryKernelAxes077
