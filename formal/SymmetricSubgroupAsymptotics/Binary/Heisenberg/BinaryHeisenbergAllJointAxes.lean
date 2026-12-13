import SymmetricSubgroupAsymptotics.Binary.Heisenberg.BinaryHeisenberg1To5FixedAxis0To14
import SymmetricSubgroupAsymptotics.Binary.Heisenberg.BinaryHeisenberg5To13FixedAxis0To14
import SymmetricSubgroupAsymptotics.Binary.Heisenberg.BinaryHeisenberg13To14FixedAxis0To14
section

/-! All original invariant axes inside the actual Heisenberg K2 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg2AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart24 chart33)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart24.space) :
    JointAxisEnvelope chart24.space chart33.space A.toSubmodule 32 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg2FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart24.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart24.space) hm)
  · exact BinaryHeisenberg2FixedAxis2.coordinate_envelope
  · exact BinaryHeisenberg2FixedAxis3.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart31.space ≤ chart24.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart31.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart24.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart32.space ≤ chart24.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart32.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart24.space) hm)
  · exact BinaryHeisenberg2FixedAxis6.coordinate_envelope
  · exact BinaryHeisenberg2FixedAxis7.coordinate_envelope
  · exact BinaryHeisenberg2FixedAxis8.coordinate_envelope
  · exact BinaryHeisenberg2FixedAxis9.coordinate_envelope
  · exact BinaryHeisenberg2FixedAxis10.coordinate_envelope
  · exact BinaryHeisenberg2FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart24.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart24.space) hm)
  · exact BinaryHeisenberg2FixedAxis13.coordinate_envelope
  · exact BinaryHeisenberg2FixedAxis14.coordinate_envelope

end SymmetricSubgroupAsymptotics.BinaryHeisenberg2AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K3 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg3AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart4 chart40)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart4.space) :
    JointAxisEnvelope chart4.space chart40.space A.toSubmodule 8 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg3FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart4.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart4.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart24.space ≤ chart4.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart24.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart4.space) hm)
  · exact BinaryHeisenberg3FixedAxis3.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart31.space ≤ chart4.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart31.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart4.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart32.space ≤ chart4.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart32.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart4.space) hm)
  · exact BinaryHeisenberg3FixedAxis6.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart15.space ≤ chart4.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart15.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart4.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart46.space ≤ chart4.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart46.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart4.space) hm)
  · exact BinaryHeisenberg3FixedAxis9.coordinate_envelope
  · exact BinaryHeisenberg3FixedAxis10.coordinate_envelope
  · exact BinaryHeisenberg3FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart4.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart4.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart33.space ≤ chart4.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart33.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart4.space) hm)
  · exact BinaryHeisenberg3FixedAxis14.coordinate_envelope

end SymmetricSubgroupAsymptotics.BinaryHeisenberg3AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K4 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg4AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart31 chart33)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart31.space) :
    JointAxisEnvelope chart31.space chart33.space A.toSubmodule 32 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg4FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart31.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart31.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart24.space ≤ chart31.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart24.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart31.space) hm)
  · exact BinaryHeisenberg4FixedAxis3.coordinate_envelope
  · exact BinaryHeisenberg4FixedAxis4.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart32.space ≤ chart31.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart32.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart31.space) hm)
  · exact BinaryHeisenberg4FixedAxis6.coordinate_envelope
  · exact BinaryHeisenberg4FixedAxis7.coordinate_envelope
  · exact BinaryHeisenberg4FixedAxis8.coordinate_envelope
  · exact BinaryHeisenberg4FixedAxis9.coordinate_envelope
  · exact BinaryHeisenberg4FixedAxis10.coordinate_envelope
  · exact BinaryHeisenberg4FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart31.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart31.space) hm)
  · exact BinaryHeisenberg4FixedAxis13.coordinate_envelope
  · exact BinaryHeisenberg4FixedAxis14.coordinate_envelope

end SymmetricSubgroupAsymptotics.BinaryHeisenberg4AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K5 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg5AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart32 chart33)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart32.space) :
    JointAxisEnvelope chart32.space chart33.space A.toSubmodule 32 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg5FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart32.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart32.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart24.space ≤ chart32.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart24.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart32.space) hm)
  · exact BinaryHeisenberg5FixedAxis3.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart31.space ≤ chart32.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart31.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart32.space) hm)
  · exact BinaryHeisenberg5FixedAxis5.coordinate_envelope
  · exact BinaryHeisenberg5FixedAxis6.coordinate_envelope
  · exact BinaryHeisenberg5FixedAxis7.coordinate_envelope
  · exact BinaryHeisenberg5FixedAxis8.coordinate_envelope
  · exact BinaryHeisenberg5FixedAxis9.coordinate_envelope
  · exact BinaryHeisenberg5FixedAxis10.coordinate_envelope
  · exact BinaryHeisenberg5FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart32.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨3, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨3, by decide⟩ 1) ∈ chart32.space) hm)
  · exact BinaryHeisenberg5FixedAxis13.coordinate_envelope
  · exact BinaryHeisenberg5FixedAxis14.coordinate_envelope

end SymmetricSubgroupAsymptotics.BinaryHeisenberg5AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K6 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg6AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart13 chart23)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart13.space) :
    JointAxisEnvelope chart13.space chart23.space A.toSubmodule 2 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg6FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart24.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart24.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart4.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart4.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart31.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart31.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart32.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart32.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)
  · exact BinaryHeisenberg6FixedAxis6.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart15.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart15.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart46.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart46.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart21.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart21.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart21.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart21.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart22.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart22.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart22.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart22.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)
  · exact BinaryHeisenberg6FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart33.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart33.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart40.space ≤ chart13.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart40.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart40.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart40.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart13.space) hm)

end SymmetricSubgroupAsymptotics.BinaryHeisenberg6AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K7 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg7AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart15 chart40)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart15.space) :
    JointAxisEnvelope chart15.space chart40.space A.toSubmodule 8 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg7FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart15.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart15.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart24.space ≤ chart15.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart24.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart15.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart4.space ≤ chart15.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart4.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart15.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart31.space ≤ chart15.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart31.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart15.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart32.space ≤ chart15.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart32.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart15.space) hm)
  · exact BinaryHeisenberg7FixedAxis6.coordinate_envelope
  · exact BinaryHeisenberg7FixedAxis7.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart46.space ≤ chart15.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart46.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart15.space) hm)
  · exact BinaryHeisenberg7FixedAxis9.coordinate_envelope
  · exact BinaryHeisenberg7FixedAxis10.coordinate_envelope
  · exact BinaryHeisenberg7FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart15.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart15.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart33.space ≤ chart15.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart33.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart15.space) hm)
  · exact BinaryHeisenberg7FixedAxis14.coordinate_envelope

end SymmetricSubgroupAsymptotics.BinaryHeisenberg7AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K8 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg8AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart46 chart40)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart46.space) :
    JointAxisEnvelope chart46.space chart40.space A.toSubmodule 8 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg8FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart46.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart46.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart24.space ≤ chart46.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart24.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart46.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart4.space ≤ chart46.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart4.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart46.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart31.space ≤ chart46.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart31.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart46.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart32.space ≤ chart46.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart32.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart46.space) hm)
  · exact BinaryHeisenberg8FixedAxis6.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart15.space ≤ chart46.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart15.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart46.space) hm)
  · exact BinaryHeisenberg8FixedAxis8.coordinate_envelope
  · exact BinaryHeisenberg8FixedAxis9.coordinate_envelope
  · exact BinaryHeisenberg8FixedAxis10.coordinate_envelope
  · exact BinaryHeisenberg8FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart46.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart46.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart33.space ≤ chart46.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart33.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart46.space) hm)
  · exact BinaryHeisenberg8FixedAxis14.coordinate_envelope

end SymmetricSubgroupAsymptotics.BinaryHeisenberg8AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K9 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg9AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart21 chart23)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart21.space) :
    JointAxisEnvelope chart21.space chart23.space A.toSubmodule 2 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg9FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart24.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart24.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart4.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart4.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart31.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart31.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart32.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart32.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart13.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart13.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart13.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart13.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart15.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart15.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart46.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart46.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)
  · exact BinaryHeisenberg9FixedAxis9.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart22.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart22.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart22.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart22.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)
  · exact BinaryHeisenberg9FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart33.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart33.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart40.space ≤ chart21.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart40.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart40.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart40.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart21.space) hm)

end SymmetricSubgroupAsymptotics.BinaryHeisenberg9AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K10 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg10AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart22 chart23)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart22.space) :
    JointAxisEnvelope chart22.space chart23.space A.toSubmodule 2 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg10FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart22.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart24.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart24.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart22.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart4.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart4.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart22.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart31.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart31.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart22.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart32.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart32.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart22.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart13.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart13.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart13.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart13.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart22.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart15.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart15.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart22.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart46.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart46.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart22.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart21.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart21.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart21.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart21.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart22.space) hm)
  · exact BinaryHeisenberg10FixedAxis10.coordinate_envelope
  · exact BinaryHeisenberg10FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart22.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart33.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart33.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart22.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart40.space ≤ chart22.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart40.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart40.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart40.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart22.space) hm)

end SymmetricSubgroupAsymptotics.BinaryHeisenberg10AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K11 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg11AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart23 chart0)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart23.space) :
    JointAxisEnvelope chart23.space chart0.space A.toSubmodule 1 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg11FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart24.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart24.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart4.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart4.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart31.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart31.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart32.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart32.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart13.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart13.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart13.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart13.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart15.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart15.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart46.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart46.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart21.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart21.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart21.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart21.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart22.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart22.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart22.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart22.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · exact BinaryHeisenberg11FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart33.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart33.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart40.space ≤ chart23.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart40.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart40.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart40.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart23.space) hm)

end SymmetricSubgroupAsymptotics.BinaryHeisenberg11AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K12 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg12AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart45 chart33)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart45.space) :
    JointAxisEnvelope chart45.space chart33.space A.toSubmodule 64 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg12FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart45.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart45.space) hm)
  · exact BinaryHeisenberg12FixedAxis2.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis3.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis4.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis5.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis6.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis7.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis8.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis9.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis10.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis11.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis12.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis13.coordinate_envelope
  · exact BinaryHeisenberg12FixedAxis14.coordinate_envelope

end SymmetricSubgroupAsymptotics.BinaryHeisenberg12AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K13 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg13AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart33 chart40)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart33.space) :
    JointAxisEnvelope chart33.space chart40.space A.toSubmodule 16 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg13FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart33.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart33.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart24.space ≤ chart33.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart24.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart33.space) hm)
  · exact BinaryHeisenberg13FixedAxis3.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart31.space ≤ chart33.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart31.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart33.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart32.space ≤ chart33.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart32.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart33.space) hm)
  · exact BinaryHeisenberg13FixedAxis6.coordinate_envelope
  · exact BinaryHeisenberg13FixedAxis7.coordinate_envelope
  · exact BinaryHeisenberg13FixedAxis8.coordinate_envelope
  · exact BinaryHeisenberg13FixedAxis9.coordinate_envelope
  · exact BinaryHeisenberg13FixedAxis10.coordinate_envelope
  · exact BinaryHeisenberg13FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart33.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart33.space) hm)
  · exact BinaryHeisenberg13FixedAxis13.coordinate_envelope
  · exact BinaryHeisenberg13FixedAxis14.coordinate_envelope

end SymmetricSubgroupAsymptotics.BinaryHeisenberg13AllJointAxes

end

end

section

/-! All original invariant axes inside the actual Heisenberg K14 kernel.
The existing complete fifteen-state registry supplies coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryHeisenberg14AllJointAxes
open BinaryHeisenbergEightNaturalHeads BinaryHeisenbergCoordinateTemplate
open BinaryRegularEightNaturalRegistry (chart40 chart23)
theorem all_axes (A : Subrepresentation rho) (hA : A.toSubmodule ≤ chart40.space) :
    JointAxisEnvelope chart40.space chart23.space A.toSubmodule 4 := by
  obtain ⟨i, rfl⟩ := complete A
  fin_cases i
  · exact BinaryHeisenberg14FixedAxis0.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart1.space ≤ chart40.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart1.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart1.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart40.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart24.space ≤ chart40.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart24.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart24.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart40.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart4.space ≤ chart40.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart4.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart4.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart40.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart31.space ≤ chart40.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart31.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart31.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart40.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart32.space ≤ chart40.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart32.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart32.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart40.space) hm)
  · exact BinaryHeisenberg14FixedAxis6.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart15.space ≤ chart40.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart15.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart15.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart40.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart46.space ≤ chart40.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart46.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart46.inclusion
      (Pi.single ⟨1, by decide⟩ 1) ∈ chart40.space) hm)
  · exact BinaryHeisenberg14FixedAxis9.coordinate_envelope
  · exact BinaryHeisenberg14FixedAxis10.coordinate_envelope
  · exact BinaryHeisenberg14FixedAxis11.coordinate_envelope
  · change BinaryRegularEightNaturalRegistry.chart45.space ≤ chart40.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart45.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart45.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart40.space) hm)
  · change BinaryRegularEightNaturalRegistry.chart33.space ≤ chart40.space at hA
    have hm := hA (show BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ BinaryRegularEightNaturalRegistry.chart33.space from ⟨_, rfl⟩)
    exact False.elim ((by decide +kernel : ¬ BinaryRegularEightNaturalRegistry.chart33.inclusion
      (Pi.single ⟨0, by decide⟩ 1) ∈ chart40.space) hm)
  · exact BinaryHeisenberg14FixedAxis14.coordinate_envelope

end SymmetricSubgroupAsymptotics.BinaryHeisenberg14AllJointAxes

end

end
