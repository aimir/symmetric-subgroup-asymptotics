import SymmetricSubgroupAsymptotics.Binary.Eight.BinaryEightTopCoordinateAction
import SymmetricSubgroupAsymptotics.Binary.Regular.BinaryRegularEightNaturalRegistryCharts
import SymmetricSubgroupAsymptotics.Binary.BinaryCoordinateDisplacementCertificate
section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T29 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop29K24Head
open BinaryEightTop29CoordinateAction
open BinaryRegularEightNaturalRegistry (chart24 chart30)

def coefficients : Fin 5 → Fin 5 → ℕ := ![![16,0,0,1,0],![16,0,2,0,0],![2,0,3,1,0],![16,0,1,1,0],![0,0,0,1,0]]
private theorem radical_mem : ∀ j : Fin 5,
    chart30.inclusion (Pi.single j 1) ∈ chart24.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 5,
    chart30.inclusion (Pi.single j 1) =
      ∑ t : Fin 5, (rho (generators t)
        (chart24.inclusion (binaryVectorOfMask 6 (coefficients j t))) -
        chart24.inclusion (binaryVectorOfMask 6 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart24.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart30.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart30.le_of_basis_mem _ radical_mem
  let term (j : Fin 5) (t : Fin 5) : W.toSubmodule :=
    ⟨chart24.inclusion (binaryVectorOfMask 6 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart30 := {
    space_le_state := hC
    termCount _ := 5
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart24.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop29K24Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T29 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop29K42Head
open BinaryEightTop29CoordinateAction
open BinaryRegularEightNaturalRegistry (chart42 chart22)

def coefficients : Fin 2 → Fin 5 → ℕ := ![![2,0,0,2,0],![0,0,0,2,0]]
private theorem radical_mem : ∀ j : Fin 2,
    chart22.inclusion (Pi.single j 1) ∈ chart42.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 2,
    chart22.inclusion (Pi.single j 1) =
      ∑ t : Fin 5, (rho (generators t)
        (chart42.inclusion (binaryVectorOfMask 3 (coefficients j t))) -
        chart42.inclusion (binaryVectorOfMask 3 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart42.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart22.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart22.le_of_basis_mem _ radical_mem
  let term (j : Fin 2) (t : Fin 5) : W.toSubmodule :=
    ⟨chart42.inclusion (binaryVectorOfMask 3 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart22 := {
    space_le_state := hC
    termCount _ := 5
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart42.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop29K42Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T29 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop29K45Head
open BinaryEightTop29CoordinateAction
open BinaryRegularEightNaturalRegistry (chart45 chart24)

def coefficients : Fin 6 → Fin 5 → ℕ := ![![8,2,0,2,0],![0,0,0,3,0],![10,2,0,1,0],![0,2,0,2,0],![0,0,0,1,0],![40,2,0,3,0]]
private theorem radical_mem : ∀ j : Fin 6,
    chart24.inclusion (Pi.single j 1) ∈ chart45.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 6,
    chart24.inclusion (Pi.single j 1) =
      ∑ t : Fin 5, (rho (generators t)
        (chart45.inclusion (binaryVectorOfMask 7 (coefficients j t))) -
        chart45.inclusion (binaryVectorOfMask 7 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart45.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart24.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart24.le_of_basis_mem _ radical_mem
  let term (j : Fin 6) (t : Fin 5) : W.toSubmodule :=
    ⟨chart45.inclusion (binaryVectorOfMask 7 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart24 := {
    space_le_state := hC
    termCount _ := 5
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart45.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop29K45Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T29 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop29K46Head
open BinaryEightTop29CoordinateAction
open BinaryRegularEightNaturalRegistry (chart46 chart42)

def coefficients : Fin 3 → Fin 5 → ℕ := ![![2,0,0,4,0],![0,0,0,2,0],![0,0,0,6,0]]
private theorem radical_mem : ∀ j : Fin 3,
    chart42.inclusion (Pi.single j 1) ∈ chart46.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 3,
    chart42.inclusion (Pi.single j 1) =
      ∑ t : Fin 5, (rho (generators t)
        (chart46.inclusion (binaryVectorOfMask 4 (coefficients j t))) -
        chart46.inclusion (binaryVectorOfMask 4 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart46.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart42.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart42.le_of_basis_mem _ radical_mem
  let term (j : Fin 3) (t : Fin 5) : W.toSubmodule :=
    ⟨chart46.inclusion (binaryVectorOfMask 4 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart42 := {
    space_le_state := hC
    termCount _ := 5
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart46.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop29K46Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T30 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop30K9Head
open BinaryEightTop30CoordinateAction
open BinaryRegularEightNaturalRegistry (chart9 chart44)

def coefficients : Fin 3 → Fin 3 → ℕ := ![![0,0,1],![0,2,0],![0,2,4]]
private theorem radical_mem : ∀ j : Fin 3,
    chart44.inclusion (Pi.single j 1) ∈ chart9.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 3,
    chart44.inclusion (Pi.single j 1) =
      ∑ t : Fin 3, (rho (generators t)
        (chart9.inclusion (binaryVectorOfMask 4 (coefficients j t))) -
        chart9.inclusion (binaryVectorOfMask 4 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart9.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart44.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart44.le_of_basis_mem _ radical_mem
  let term (j : Fin 3) (t : Fin 3) : W.toSubmodule :=
    ⟨chart9.inclusion (binaryVectorOfMask 4 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart44 := {
    space_le_state := hC
    termCount _ := 3
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart9.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop30K9Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T30 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop30K20Head
open BinaryEightTop30CoordinateAction
open BinaryRegularEightNaturalRegistry (chart20 chart23)

def coefficients : Fin 1 → Fin 3 → ℕ := ![![0,0,1]]
private theorem radical_mem : ∀ j : Fin 1,
    chart23.inclusion (Pi.single j 1) ∈ chart20.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 1,
    chart23.inclusion (Pi.single j 1) =
      ∑ t : Fin 3, (rho (generators t)
        (chart20.inclusion (binaryVectorOfMask 2 (coefficients j t))) -
        chart20.inclusion (binaryVectorOfMask 2 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart20.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart23.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart23.le_of_basis_mem _ radical_mem
  let term (j : Fin 1) (t : Fin 3) : W.toSubmodule :=
    ⟨chart20.inclusion (binaryVectorOfMask 2 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart23 := {
    space_le_state := hC
    termCount _ := 3
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart20.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop30K20Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T30 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop30K23Head
open BinaryEightTop30CoordinateAction
open BinaryRegularEightNaturalRegistry (chart23 chart0)

def coefficients : Fin 0 → Fin 3 → ℕ := ![]
private theorem radical_mem : ∀ j : Fin 0,
    chart0.inclusion (Pi.single j 1) ∈ chart23.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 0,
    chart0.inclusion (Pi.single j 1) =
      ∑ t : Fin 3, (rho (generators t)
        (chart23.inclusion (binaryVectorOfMask 1 (coefficients j t))) -
        chart23.inclusion (binaryVectorOfMask 1 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart23.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart0.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart0.le_of_basis_mem _ radical_mem
  let term (j : Fin 0) (t : Fin 3) : W.toSubmodule :=
    ⟨chart23.inclusion (binaryVectorOfMask 1 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart0 := {
    space_le_state := hC
    termCount _ := 3
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart23.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop30K23Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T30 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop30K29Head
open BinaryEightTop30CoordinateAction
open BinaryRegularEightNaturalRegistry (chart29 chart37)

def coefficients : Fin 5 → Fin 3 → ℕ := ![![0,0,1],![2,0,0],![1,0,0],![2,2,0],![0,1,1]]
private theorem radical_mem : ∀ j : Fin 5,
    chart37.inclusion (Pi.single j 1) ∈ chart29.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 5,
    chart37.inclusion (Pi.single j 1) =
      ∑ t : Fin 3, (rho (generators t)
        (chart29.inclusion (binaryVectorOfMask 6 (coefficients j t))) -
        chart29.inclusion (binaryVectorOfMask 6 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart29.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart37.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart37.le_of_basis_mem _ radical_mem
  let term (j : Fin 5) (t : Fin 3) : W.toSubmodule :=
    ⟨chart29.inclusion (binaryVectorOfMask 6 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart37 := {
    space_le_state := hC
    termCount _ := 3
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart29.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop30K29Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T30 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop30K37Head
open BinaryEightTop30CoordinateAction
open BinaryRegularEightNaturalRegistry (chart37 chart9)

def coefficients : Fin 4 → Fin 3 → ℕ := ![![0,1,0],![0,1,2],![1,1,2],![0,3,2]]
private theorem radical_mem : ∀ j : Fin 4,
    chart9.inclusion (Pi.single j 1) ∈ chart37.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 4,
    chart9.inclusion (Pi.single j 1) =
      ∑ t : Fin 3, (rho (generators t)
        (chart37.inclusion (binaryVectorOfMask 5 (coefficients j t))) -
        chart37.inclusion (binaryVectorOfMask 5 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart37.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart9.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart9.le_of_basis_mem _ radical_mem
  let term (j : Fin 4) (t : Fin 3) : W.toSubmodule :=
    ⟨chart37.inclusion (binaryVectorOfMask 5 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart9 := {
    space_le_state := hC
    termCount _ := 3
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart37.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop30K37Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T30 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop30K44Head
open BinaryEightTop30CoordinateAction
open BinaryRegularEightNaturalRegistry (chart44 chart20)

def coefficients : Fin 2 → Fin 3 → ℕ := ![![0,0,1],![0,1,0]]
private theorem radical_mem : ∀ j : Fin 2,
    chart20.inclusion (Pi.single j 1) ∈ chart44.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 2,
    chart20.inclusion (Pi.single j 1) =
      ∑ t : Fin 3, (rho (generators t)
        (chart44.inclusion (binaryVectorOfMask 3 (coefficients j t))) -
        chart44.inclusion (binaryVectorOfMask 3 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart44.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart20.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart20.le_of_basis_mem _ radical_mem
  let term (j : Fin 2) (t : Fin 3) : W.toSubmodule :=
    ⟨chart44.inclusion (binaryVectorOfMask 3 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart20 := {
    space_le_state := hC
    termCount _ := 3
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart44.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop30K44Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T30 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop30K45Head
open BinaryEightTop30CoordinateAction
open BinaryRegularEightNaturalRegistry (chart45 chart29)

def coefficients : Fin 6 → Fin 3 → ℕ := ![![0,0,1],![2,4,0],![4,0,0],![2,2,0],![0,5,1],![0,4,0]]
private theorem radical_mem : ∀ j : Fin 6,
    chart29.inclusion (Pi.single j 1) ∈ chart45.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 6,
    chart29.inclusion (Pi.single j 1) =
      ∑ t : Fin 3, (rho (generators t)
        (chart45.inclusion (binaryVectorOfMask 7 (coefficients j t))) -
        chart45.inclusion (binaryVectorOfMask 7 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart45.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart29.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart29.le_of_basis_mem _ radical_mem
  let term (j : Fin 6) (t : Fin 3) : W.toSubmodule :=
    ⟨chart45.inclusion (binaryVectorOfMask 7 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart29 := {
    space_le_state := hC
    termCount _ := 3
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart45.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop30K45Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T31 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop31K26Head
open BinaryEightTop31CoordinateAction
open BinaryRegularEightNaturalRegistry (chart26 chart37)

def coefficients : Fin 5 → Fin 3 → ℕ := ![![0,1,0],![1,8,2],![1,10,2],![1,8,0],![1,1,0]]
private theorem radical_mem : ∀ j : Fin 5,
    chart37.inclusion (Pi.single j 1) ∈ chart26.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 5,
    chart37.inclusion (Pi.single j 1) =
      ∑ t : Fin 3, (rho (generators t)
        (chart26.inclusion (binaryVectorOfMask 6 (coefficients j t))) -
        chart26.inclusion (binaryVectorOfMask 6 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart26.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart37.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart37.le_of_basis_mem _ radical_mem
  let term (j : Fin 5) (t : Fin 3) : W.toSubmodule :=
    ⟨chart26.inclusion (binaryVectorOfMask 6 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart37 := {
    space_le_state := hC
    termCount _ := 3
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart26.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop31K26Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T31 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop31K29Head
open BinaryEightTop31CoordinateAction
open BinaryRegularEightNaturalRegistry (chart29 chart37)

def coefficients : Fin 5 → Fin 3 → ℕ := ![![0,1,0],![1,8,2],![1,11,2],![1,8,0],![1,1,0]]
private theorem radical_mem : ∀ j : Fin 5,
    chart37.inclusion (Pi.single j 1) ∈ chart29.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 5,
    chart37.inclusion (Pi.single j 1) =
      ∑ t : Fin 3, (rho (generators t)
        (chart29.inclusion (binaryVectorOfMask 6 (coefficients j t))) -
        chart29.inclusion (binaryVectorOfMask 6 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart29.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart37.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart37.le_of_basis_mem _ radical_mem
  let term (j : Fin 5) (t : Fin 3) : W.toSubmodule :=
    ⟨chart29.inclusion (binaryVectorOfMask 6 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart37 := {
    space_le_state := hC
    termCount _ := 3
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart29.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop31K29Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T31 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop31K31Head
open BinaryEightTop31CoordinateAction
open BinaryRegularEightNaturalRegistry (chart31 chart37)

def coefficients : Fin 5 → Fin 3 → ℕ := ![![0,0,1],![1,8,3],![1,10,3],![1,8,0],![1,0,1]]
private theorem radical_mem : ∀ j : Fin 5,
    chart37.inclusion (Pi.single j 1) ∈ chart31.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 5,
    chart37.inclusion (Pi.single j 1) =
      ∑ t : Fin 3, (rho (generators t)
        (chart31.inclusion (binaryVectorOfMask 6 (coefficients j t))) -
        chart31.inclusion (binaryVectorOfMask 6 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart31.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart37.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart37.le_of_basis_mem _ radical_mem
  let term (j : Fin 5) (t : Fin 3) : W.toSubmodule :=
    ⟨chart31.inclusion (binaryVectorOfMask 6 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart37 := {
    space_le_state := hC
    termCount _ := 3
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart31.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop31K31Head

end

end

section

/-! ONE selected larger-top head certificate. The actual invariant W
may come from any original source; only its literal coordinate space is
identified. All displayed relations are genuine original8T31 displacements. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.BinaryEightTop31K37Head
open BinaryEightTop31CoordinateAction
open BinaryRegularEightNaturalRegistry (chart37 chart9)

def coefficients : Fin 4 → Fin 3 → ℕ := ![![1,0,0],![1,8,2],![1,10,2],![1,8,0]]
private theorem radical_mem : ∀ j : Fin 4,
    chart9.inclusion (Pi.single j 1) ∈ chart37.space := by decide +kernel
private theorem radical_eq : ∀ j : Fin 4,
    chart9.inclusion (Pi.single j 1) =
      ∑ t : Fin 3, (rho (generators t)
        (chart37.inclusion (binaryVectorOfMask 5 (coefficients j t))) -
        chart37.inclusion (binaryVectorOfMask 5 (coefficients j t))) := by decide +kernel

theorem head_le_one (W : Subrepresentation rho)
    (hW : W.toSubmodule = chart37.space) :
    Module.finrank (ZMod 2) W.toRepresentation.Coinvariants ≤ 1 := by
  have hC : chart9.space ≤ W.toSubmodule := by
    rw [hW]
    exact chart9.le_of_basis_mem _ radical_mem
  let term (j : Fin 4) (t : Fin 3) : W.toSubmodule :=
    ⟨chart37.inclusion (binaryVectorOfMask 5 (coefficients j t)), by
      rw [hW]
      exact ⟨_,rfl⟩⟩
  let D : BinaryCoordinateDisplacementCertificate rho generators W chart9 := {
    space_le_state := hC
    termCount _ := 3
    termGenerator _ t := t
    termVector := term
    basis_eq j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using! radical_eq j }
  apply representationCoinvariants_finrank_le_of_displacementSubspace
    rho generators W D.submodule 1 D.le_generatorDisplacementSpan
  rw [D.finrank,hW,chart37.finrank]

end SymmetricSubgroupAsymptotics.BinaryEightTop31K37Head

end

end
