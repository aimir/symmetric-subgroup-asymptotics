module

public import SymmetricSubgroupAsymptotics.Certificates.KernelAxes.PilotBase
section

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryKernelAxes077
local instance pilotChart000Group : Group Source := BinaryTopSource046.group

def chart0 : BinaryCoordinateSpace 8 0 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[] else #[]) else (if i.val < 3 then #[] else #[])) else (if i.val < 6 then (if i.val < 5 then #[] else #[]) else (if i.val < 7 then #[] else #[]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v (0)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive0 : ∀ i j,
    action (generators i) (chart0.inclusion (Pi.single j 1))∈chart0.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative0 : ∀ i j,
    action (generators i)⁻¹ (chart0.inclusion (Pi.single j 1))∈chart0.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state0 : Subrepresentation action :=
  chart0.subrepresentationOfGenerators action generators generators_full positive0 negative0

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
local instance pilotChart001Group : Group Source := BinaryTopSource046.group

def chart1 : BinaryCoordinateSpace 8 1 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1] else #[1]) else (if i.val < 3 then #[1] else #[1])) else (if i.val < 6 then (if i.val < 5 then #[1] else #[1]) else (if i.val < 7 then #[1] else #[1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v (7)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive1 : ∀ i j,
    action (generators i) (chart1.inclusion (Pi.single j 1))∈chart1.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative1 : ∀ i j,
    action (generators i)⁻¹ (chart1.inclusion (Pi.single j 1))∈chart1.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state1 : Subrepresentation action :=
  chart1.subrepresentationOfGenerators action generators generators_full positive1 negative1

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
local instance pilotChart003Group : Group Source := BinaryTopSource046.group

def chart3 : BinaryCoordinateSpace 8 2 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[0,1] else #[1,0]) else (if i.val < 3 then #[1,0] else #[0,1])) else (if i.val < 6 then (if i.val < 5 then #[1,0] else #[1,0]) else (if i.val < 7 then #[0,1] else #[0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 1 then 5 else 7))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive3 : ∀ i j,
    action (generators i) (chart3.inclusion (Pi.single j 1))∈chart3.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative3 : ∀ i j,
    action (generators i)⁻¹ (chart3.inclusion (Pi.single j 1))∈chart3.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state3 : Subrepresentation action :=
  chart3.subrepresentationOfGenerators action generators generators_full positive3 negative3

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
local instance pilotChart004Group : Group Source := BinaryTopSource046.group

def chart4 : BinaryCoordinateSpace 8 2 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0] else #[0,1]) else (if i.val < 3 then #[0,1] else #[1,0])) else (if i.val < 6 then (if i.val < 5 then #[1,0] else #[1,0]) else (if i.val < 7 then #[0,1] else #[0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 1 then 5 else 7))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive4 : ∀ i j,
    action (generators i) (chart4.inclusion (Pi.single j 1))∈chart4.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative4 : ∀ i j,
    action (generators i)⁻¹ (chart4.inclusion (Pi.single j 1))∈chart4.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state4 : Subrepresentation action :=
  chart4.subrepresentationOfGenerators action generators generators_full positive4 negative4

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
local instance pilotChart005Group : Group Source := BinaryTopSource046.group

def chart5 : BinaryCoordinateSpace 8 3 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,0] else #[1,1,1]) else (if i.val < 3 then #[1,1,1] else #[1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,0] else #[0,1,0]) else (if i.val < 7 then #[0,0,1] else #[0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 1 then 3 else (if j.val < 2 then 5 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive5 : ∀ i j,
    action (generators i) (chart5.inclusion (Pi.single j 1))∈chart5.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative5 : ∀ i j,
    action (generators i)⁻¹ (chart5.inclusion (Pi.single j 1))∈chart5.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state5 : Subrepresentation action :=
  chart5.subrepresentationOfGenerators action generators generators_full positive5 negative5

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
local instance pilotChart006Group : Group Source := BinaryTopSource046.group

def chart6 : BinaryCoordinateSpace 8 3 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,1,1] else #[1,0,0]) else (if i.val < 3 then #[1,1,1] else #[1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,0] else #[0,0,1]) else (if i.val < 7 then #[0,1,0] else #[0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 1 then 3 else (if j.val < 2 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive6 : ∀ i j,
    action (generators i) (chart6.inclusion (Pi.single j 1))∈chart6.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative6 : ∀ i j,
    action (generators i)⁻¹ (chart6.inclusion (Pi.single j 1))∈chart6.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state6 : Subrepresentation action :=
  chart6.subrepresentationOfGenerators action generators generators_full positive6 negative6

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
local instance pilotChart007Group : Group Source := BinaryTopSource046.group

def chart7 : BinaryCoordinateSpace 8 3 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,1,1] else #[1,1,1]) else (if i.val < 3 then #[1,0,0] else #[1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1] else #[0,1,0]) else (if i.val < 7 then #[0,1,0] else #[0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 1 then 3 else (if j.val < 2 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive7 : ∀ i j,
    action (generators i) (chart7.inclusion (Pi.single j 1))∈chart7.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative7 : ∀ i j,
    action (generators i)⁻¹ (chart7.inclusion (Pi.single j 1))∈chart7.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state7 : Subrepresentation action :=
  chart7.subrepresentationOfGenerators action generators generators_full positive7 negative7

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
local instance pilotChart008Group : Group Source := BinaryTopSource046.group

def chart8 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,0,0] else #[1,0,0,0]) else (if i.val < 3 then #[0,1,0,0] else #[0,1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,0,1] else #[0,0,1,0]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 1 else 3) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive8 : ∀ i j,
    action (generators i) (chart8.inclusion (Pi.single j 1))∈chart8.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative8 : ∀ i j,
    action (generators i)⁻¹ (chart8.inclusion (Pi.single j 1))∈chart8.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state8 : Subrepresentation action :=
  chart8.subrepresentationOfGenerators action generators generators_full positive8 negative8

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
local instance pilotChart009Group : Group Source := BinaryTopSource046.group

def chart9 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,0,0] else #[0,1,0,0]) else (if i.val < 3 then #[1,0,0,0] else #[0,1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1,0] else #[0,0,0,1]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive9 : ∀ i j,
    action (generators i) (chart9.inclusion (Pi.single j 1))∈chart9.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative9 : ∀ i j,
    action (generators i)⁻¹ (chart9.inclusion (Pi.single j 1))∈chart9.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state9 : Subrepresentation action :=
  chart9.subrepresentationOfGenerators action generators generators_full positive9 negative9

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
local instance pilotChart010Group : Group Source := BinaryTopSource046.group

def chart10 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[0,1,0,0] else #[1,0,0,0]) else (if i.val < 3 then #[1,0,0,0] else #[0,1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1,0] else #[0,0,1,0]) else (if i.val < 7 then #[0,0,0,1] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 5 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive10 : ∀ i j,
    action (generators i) (chart10.inclusion (Pi.single j 1))∈chart10.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative10 : ∀ i j,
    action (generators i)⁻¹ (chart10.inclusion (Pi.single j 1))∈chart10.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state10 : Subrepresentation action :=
  chart10.subrepresentationOfGenerators action generators generators_full positive10 negative10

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
local instance pilotChart011Group : Group Source := BinaryTopSource046.group

def chart11 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,1,1,0] else #[1,1,0,1]) else (if i.val < 3 then #[1,0,1,1] else #[1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,1,1] else #[0,1,0,0]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 3 else 5) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive11 : ∀ i j,
    action (generators i) (chart11.inclusion (Pi.single j 1))∈chart11.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative11 : ∀ i j,
    action (generators i)⁻¹ (chart11.inclusion (Pi.single j 1))∈chart11.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state11 : Subrepresentation action :=
  chart11.subrepresentationOfGenerators action generators generators_full positive11 negative11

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
local instance pilotChart012Group : Group Source := BinaryTopSource046.group

def chart12 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,1,0,1] else #[1,0,1,1]) else (if i.val < 3 then #[1,1,1,0] else #[1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,1,1] else #[0,1,0,0]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 3 else 5) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive12 : ∀ i j,
    action (generators i) (chart12.inclusion (Pi.single j 1))∈chart12.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative12 : ∀ i j,
    action (generators i)⁻¹ (chart12.inclusion (Pi.single j 1))∈chart12.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state12 : Subrepresentation action :=
  chart12.subrepresentationOfGenerators action generators generators_full positive12 negative12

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
local instance pilotChart013Group : Group Source := BinaryTopSource046.group

def chart13 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,1,1] else #[1,1,1,0]) else (if i.val < 3 then #[1,1,0,1] else #[1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,1,1] else #[0,1,0,0]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 3 else 5) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive13 : ∀ i j,
    action (generators i) (chart13.inclusion (Pi.single j 1))∈chart13.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative13 : ∀ i j,
    action (generators i)⁻¹ (chart13.inclusion (Pi.single j 1))∈chart13.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state13 : Subrepresentation action :=
  chart13.subrepresentationOfGenerators action generators generators_full positive13 negative13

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
local instance pilotChart014Group : Group Source := BinaryTopSource046.group

def chart14 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,1,1] else #[1,1,0,1]) else (if i.val < 3 then #[1,1,1,0] else #[1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,1,1] else #[0,1,0,0]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 3 else 5) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive14 : ∀ i j,
    action (generators i) (chart14.inclusion (Pi.single j 1))∈chart14.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative14 : ∀ i j,
    action (generators i)⁻¹ (chart14.inclusion (Pi.single j 1))∈chart14.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state14 : Subrepresentation action :=
  chart14.subrepresentationOfGenerators action generators generators_full positive14 negative14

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
local instance pilotChart015Group : Group Source := BinaryTopSource046.group

def chart15 : BinaryCoordinateSpace 8 5 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,1,1,0] else #[1,0,0,0,0]) else (if i.val < 3 then #[0,1,1,1,0] else #[0,1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1,1,1] else #[0,0,1,0,0]) else (if i.val < 7 then #[0,0,0,1,0] else #[0,0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 1 else 3) else (if j.val < 3 then 5 else (if j.val < 4 then 6 else 7))))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive15 : ∀ i j,
    action (generators i) (chart15.inclusion (Pi.single j 1))∈chart15.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative15 : ∀ i j,
    action (generators i)⁻¹ (chart15.inclusion (Pi.single j 1))∈chart15.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state15 : Subrepresentation action :=
  chart15.subrepresentationOfGenerators action generators generators_full positive15 negative15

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
local instance pilotChart016Group : Group Source := BinaryTopSource046.group

def chart16 : BinaryCoordinateSpace 8 5 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,1,0,1] else #[0,1,1,0,1]) else (if i.val < 3 then #[1,0,0,0,0] else #[0,1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1,1,1] else #[0,0,1,0,0]) else (if i.val < 7 then #[0,0,0,1,0] else #[0,0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 5 else (if j.val < 4 then 6 else 7))))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive16 : ∀ i j,
    action (generators i) (chart16.inclusion (Pi.single j 1))∈chart16.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative16 : ∀ i j,
    action (generators i)⁻¹ (chart16.inclusion (Pi.single j 1))∈chart16.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state16 : Subrepresentation action :=
  chart16.subrepresentationOfGenerators action generators generators_full positive16 negative16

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
local instance pilotChart017Group : Group Source := BinaryTopSource046.group

def chart17 : BinaryCoordinateSpace 8 5 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[0,1,0,1,1] else #[1,0,0,1,1]) else (if i.val < 3 then #[1,0,0,0,0] else #[0,1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1,1,1] else #[0,0,1,0,0]) else (if i.val < 7 then #[0,0,0,1,0] else #[0,0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 5 else (if j.val < 4 then 6 else 7))))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive17 : ∀ i j,
    action (generators i) (chart17.inclusion (Pi.single j 1))∈chart17.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative17 : ∀ i j,
    action (generators i)⁻¹ (chart17.inclusion (Pi.single j 1))∈chart17.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state17 : Subrepresentation action :=
  chart17.subrepresentationOfGenerators action generators generators_full positive17 negative17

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
local instance pilotChart018Group : Group Source := BinaryTopSource046.group

def chart18 : BinaryCoordinateSpace 8 6 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,1,1,0,0,0] else #[1,0,0,0,0,0]) else (if i.val < 3 then #[0,1,0,0,0,0] else #[0,0,1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,0,1,1,1] else #[0,0,0,1,0,0]) else (if i.val < 7 then #[0,0,0,0,1,0] else #[0,0,0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 3 then (if j.val < 1 then 1 else (if j.val < 2 then 2 else 3)) else (if j.val < 4 then 5 else (if j.val < 5 then 6 else 7))))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive18 : ∀ i j,
    action (generators i) (chart18.inclusion (Pi.single j 1))∈chart18.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative18 : ∀ i j,
    action (generators i)⁻¹ (chart18.inclusion (Pi.single j 1))∈chart18.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state18 : Subrepresentation action :=
  chart18.subrepresentationOfGenerators action generators generators_full positive18 negative18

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
local instance pilotChart000Group : Group Source := BinaryTopSource056.group

def chart0 : BinaryCoordinateSpace 8 0 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[] else #[]) else (if i.val < 3 then #[] else #[])) else (if i.val < 6 then (if i.val < 5 then #[] else #[]) else (if i.val < 7 then #[] else #[]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v (0)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive0 : ∀ i j,
    action (generators i) (chart0.inclusion (Pi.single j 1))∈chart0.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative0 : ∀ i j,
    action (generators i)⁻¹ (chart0.inclusion (Pi.single j 1))∈chart0.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state0 : Subrepresentation action :=
  chart0.subrepresentationOfGenerators action generators generators_full positive0 negative0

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
local instance pilotChart001Group : Group Source := BinaryTopSource056.group

def chart1 : BinaryCoordinateSpace 8 1 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1] else #[1]) else (if i.val < 3 then #[1] else #[1])) else (if i.val < 6 then (if i.val < 5 then #[1] else #[1]) else (if i.val < 7 then #[1] else #[1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v (7)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive1 : ∀ i j,
    action (generators i) (chart1.inclusion (Pi.single j 1))∈chart1.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative1 : ∀ i j,
    action (generators i)⁻¹ (chart1.inclusion (Pi.single j 1))∈chart1.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state1 : Subrepresentation action :=
  chart1.subrepresentationOfGenerators action generators generators_full positive1 negative1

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
local instance pilotChart002Group : Group Source := BinaryTopSource056.group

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
local instance pilotChart003Group : Group Source := BinaryTopSource056.group

def chart3 : BinaryCoordinateSpace 8 3 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,0] else #[1,1,1]) else (if i.val < 3 then #[1,1,1] else #[1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,0] else #[0,1,0]) else (if i.val < 7 then #[0,0,1] else #[0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 1 then 3 else (if j.val < 2 then 5 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive3 : ∀ i j,
    action (generators i) (chart3.inclusion (Pi.single j 1))∈chart3.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative3 : ∀ i j,
    action (generators i)⁻¹ (chart3.inclusion (Pi.single j 1))∈chart3.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state3 : Subrepresentation action :=
  chart3.subrepresentationOfGenerators action generators generators_full positive3 negative3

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
local instance pilotChart004Group : Group Source := BinaryTopSource056.group

def chart4 : BinaryCoordinateSpace 8 3 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,1,1] else #[1,0,0]) else (if i.val < 3 then #[1,1,1] else #[1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,0] else #[0,0,1]) else (if i.val < 7 then #[0,1,0] else #[0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 1 then 3 else (if j.val < 2 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive4 : ∀ i j,
    action (generators i) (chart4.inclusion (Pi.single j 1))∈chart4.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative4 : ∀ i j,
    action (generators i)⁻¹ (chart4.inclusion (Pi.single j 1))∈chart4.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state4 : Subrepresentation action :=
  chart4.subrepresentationOfGenerators action generators generators_full positive4 negative4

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
local instance pilotChart005Group : Group Source := BinaryTopSource056.group

def chart5 : BinaryCoordinateSpace 8 3 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,1,1] else #[1,1,1]) else (if i.val < 3 then #[1,0,0] else #[1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1] else #[0,1,0]) else (if i.val < 7 then #[0,1,0] else #[0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 1 then 3 else (if j.val < 2 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive5 : ∀ i j,
    action (generators i) (chart5.inclusion (Pi.single j 1))∈chart5.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative5 : ∀ i j,
    action (generators i)⁻¹ (chart5.inclusion (Pi.single j 1))∈chart5.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state5 : Subrepresentation action :=
  chart5.subrepresentationOfGenerators action generators generators_full positive5 negative5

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
local instance pilotChart006Group : Group Source := BinaryTopSource056.group

def chart6 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,0,0] else #[1,0,0,0]) else (if i.val < 3 then #[0,1,0,0] else #[0,1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,0,1] else #[0,0,1,0]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 1 else 3) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive6 : ∀ i j,
    action (generators i) (chart6.inclusion (Pi.single j 1))∈chart6.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative6 : ∀ i j,
    action (generators i)⁻¹ (chart6.inclusion (Pi.single j 1))∈chart6.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state6 : Subrepresentation action :=
  chart6.subrepresentationOfGenerators action generators generators_full positive6 negative6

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
local instance pilotChart007Group : Group Source := BinaryTopSource056.group

def chart7 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,0,0] else #[0,1,0,0]) else (if i.val < 3 then #[1,0,0,0] else #[0,1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1,0] else #[0,0,0,1]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive7 : ∀ i j,
    action (generators i) (chart7.inclusion (Pi.single j 1))∈chart7.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative7 : ∀ i j,
    action (generators i)⁻¹ (chart7.inclusion (Pi.single j 1))∈chart7.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state7 : Subrepresentation action :=
  chart7.subrepresentationOfGenerators action generators generators_full positive7 negative7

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
local instance pilotChart008Group : Group Source := BinaryTopSource056.group

def chart8 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[0,1,0,0] else #[1,0,0,0]) else (if i.val < 3 then #[1,0,0,0] else #[0,1,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1,0] else #[0,0,1,0]) else (if i.val < 7 then #[0,0,0,1] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 5 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive8 : ∀ i j,
    action (generators i) (chart8.inclusion (Pi.single j 1))∈chart8.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative8 : ∀ i j,
    action (generators i)⁻¹ (chart8.inclusion (Pi.single j 1))∈chart8.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state8 : Subrepresentation action :=
  chart8.subrepresentationOfGenerators action generators generators_full positive8 negative8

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
local instance pilotChart009Group : Group Source := BinaryTopSource056.group

def chart9 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,1,1,0] else #[1,1,0,1]) else (if i.val < 3 then #[1,0,1,1] else #[1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,1,1] else #[0,1,0,0]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 3 else 5) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive9 : ∀ i j,
    action (generators i) (chart9.inclusion (Pi.single j 1))∈chart9.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative9 : ∀ i j,
    action (generators i)⁻¹ (chart9.inclusion (Pi.single j 1))∈chart9.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state9 : Subrepresentation action :=
  chart9.subrepresentationOfGenerators action generators generators_full positive9 negative9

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
local instance pilotChart010Group : Group Source := BinaryTopSource056.group

def chart10 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,1,0,1] else #[1,0,1,1]) else (if i.val < 3 then #[1,1,1,0] else #[1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,1,1] else #[0,1,0,0]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 3 else 5) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive10 : ∀ i j,
    action (generators i) (chart10.inclusion (Pi.single j 1))∈chart10.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative10 : ∀ i j,
    action (generators i)⁻¹ (chart10.inclusion (Pi.single j 1))∈chart10.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state10 : Subrepresentation action :=
  chart10.subrepresentationOfGenerators action generators generators_full positive10 negative10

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
local instance pilotChart011Group : Group Source := BinaryTopSource056.group

def chart11 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,1,1] else #[1,1,1,0]) else (if i.val < 3 then #[1,1,0,1] else #[1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,1,1] else #[0,1,0,0]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 3 else 5) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive11 : ∀ i j,
    action (generators i) (chart11.inclusion (Pi.single j 1))∈chart11.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative11 : ∀ i j,
    action (generators i)⁻¹ (chart11.inclusion (Pi.single j 1))∈chart11.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state11 : Subrepresentation action :=
  chart11.subrepresentationOfGenerators action generators generators_full positive11 negative11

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
local instance pilotChart012Group : Group Source := BinaryTopSource056.group

def chart12 : BinaryCoordinateSpace 8 4 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,1,1] else #[1,1,0,1]) else (if i.val < 3 then #[1,1,1,0] else #[1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,1,1,1] else #[0,1,0,0]) else (if i.val < 7 then #[0,0,1,0] else #[0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 3 else 5) else (if j.val < 3 then 6 else 7)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive12 : ∀ i j,
    action (generators i) (chart12.inclusion (Pi.single j 1))∈chart12.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative12 : ∀ i j,
    action (generators i)⁻¹ (chart12.inclusion (Pi.single j 1))∈chart12.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state12 : Subrepresentation action :=
  chart12.subrepresentationOfGenerators action generators generators_full positive12 negative12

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
local instance pilotChart013Group : Group Source := BinaryTopSource056.group

def chart13 : BinaryCoordinateSpace 8 5 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,1,1,0] else #[1,0,0,0,0]) else (if i.val < 3 then #[0,1,1,1,0] else #[0,1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1,1,1] else #[0,0,1,0,0]) else (if i.val < 7 then #[0,0,0,1,0] else #[0,0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 1 else 3) else (if j.val < 3 then 5 else (if j.val < 4 then 6 else 7))))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive13 : ∀ i j,
    action (generators i) (chart13.inclusion (Pi.single j 1))∈chart13.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative13 : ∀ i j,
    action (generators i)⁻¹ (chart13.inclusion (Pi.single j 1))∈chart13.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state13 : Subrepresentation action :=
  chart13.subrepresentationOfGenerators action generators generators_full positive13 negative13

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
local instance pilotChart014Group : Group Source := BinaryTopSource056.group

def chart14 : BinaryCoordinateSpace 8 5 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,0,1,0,1] else #[0,1,1,0,1]) else (if i.val < 3 then #[1,0,0,0,0] else #[0,1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1,1,1] else #[0,0,1,0,0]) else (if i.val < 7 then #[0,0,0,1,0] else #[0,0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 5 else (if j.val < 4 then 6 else 7))))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive14 : ∀ i j,
    action (generators i) (chart14.inclusion (Pi.single j 1))∈chart14.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative14 : ∀ i j,
    action (generators i)⁻¹ (chart14.inclusion (Pi.single j 1))∈chart14.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state14 : Subrepresentation action :=
  chart14.subrepresentationOfGenerators action generators generators_full positive14 negative14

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
local instance pilotChart015Group : Group Source := BinaryTopSource056.group

def chart15 : BinaryCoordinateSpace 8 5 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[0,1,0,1,1] else #[1,0,0,1,1]) else (if i.val < 3 then #[1,0,0,0,0] else #[0,1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,1,1,1] else #[0,0,1,0,0]) else (if i.val < 7 then #[0,0,0,1,0] else #[0,0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 2 then (if j.val < 1 then 2 else 3) else (if j.val < 3 then 5 else (if j.val < 4 then 6 else 7))))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive15 : ∀ i j,
    action (generators i) (chart15.inclusion (Pi.single j 1))∈chart15.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative15 : ∀ i j,
    action (generators i)⁻¹ (chart15.inclusion (Pi.single j 1))∈chart15.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state15 : Subrepresentation action :=
  chart15.subrepresentationOfGenerators action generators generators_full positive15 negative15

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
local instance pilotChart016Group : Group Source := BinaryTopSource056.group

def chart16 : BinaryCoordinateSpace 8 6 where
  inclusion := Matrix.mulVecLin (fun i j => (((if i.val < 4 then (if i.val < 2 then (if i.val < 1 then #[1,1,1,0,0,0] else #[1,0,0,0,0,0]) else (if i.val < 3 then #[0,1,0,0,0,0] else #[0,0,1,0,0,0])) else (if i.val < 6 then (if i.val < 5 then #[0,0,0,1,1,1] else #[0,0,0,1,0,0]) else (if i.val < 7 then #[0,0,0,0,1,0] else #[0,0,0,0,0,1]))) : Array (ZMod 2))[j.val]!))
  coordinates := {
    toFun v j := v ((if j.val < 3 then (if j.val < 1 then 1 else (if j.val < 2 then 2 else 3)) else (if j.val < 4 then 5 else (if j.val < 5 then 6 else 7))))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  left_inverse := by decide +kernel

theorem positive16 : ∀ i j,
    action (generators i) (chart16.inclusion (Pi.single j 1))∈chart16.space := by
  simp only [action_numeric]
  decide +kernel
theorem negative16 : ∀ i j,
    action (generators i)⁻¹ (chart16.inclusion (Pi.single j 1))∈chart16.space := by
  simp only [action_inverse_numeric]
  decide +kernel

def state16 : Subrepresentation action :=
  chart16.subrepresentationOfGenerators action generators generators_full positive16 negative16

end SymmetricSubgroupAsymptotics.BinaryKernelAxes097

end
end

end
