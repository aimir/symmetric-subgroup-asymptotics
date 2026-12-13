import SymmetricSubgroupAsymptotics.Binary.BinarySplitRegular46FullConstantStabilizerData

/-! Structural use of separately checked finite stabilizer facts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section
open scoped Classical
namespace SymmetricSubgroupAsymptotics.BinarySplitRegular46FullConstantStabilizer
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem kill_state (i : Fin 128) (v : V) (hv : v ∈ state.space) :
    rowAction i v - v ∈ radical.space := by
  have h : v ∈ radical.space.comap ((rowAction i : V →ₗ[ZMod 2] V) - (LinearMap.id : V →ₗ[ZMod 2] V)) :=
    (state.le_of_basis_mem (radical.space.comap ((rowAction i : V →ₗ[ZMod 2] V) - (LinearMap.id : V →ₗ[ZMod 2] V))) (fun j => by
      change ((rowAction i : V →ₗ[ZMod 2] V) - (LinearMap.id : V →ₗ[ZMod 2] V)) (state.inclusion (Pi.single j 1)) ∈ radical.space
      simpa only [LinearMap.sub_apply, LinearMap.id_apply] using! kill_basis i j)) hv
  change ((rowAction i : V →ₗ[ZMod 2] V) - (LinearMap.id : V →ₗ[ZMod 2] V)) v ∈ radical.space at h
  simpa only [LinearMap.sub_apply, LinearMap.id_apply] using! h
theorem count_bound (v : V) (hv : v ∉ state.space) :
    Nat.card {i : Fin 128 // rowAction i v - v ∈ radical.space} ≤ 16 :=
  linear_stabilizer_count_le_of_quotient_representatives rowAction state.space radical.space projection sectionMap
    (linear_quotient_defect_mem_of_basis state.space projection sectionMap quotient_basis)
    kill_state 16 section_count v hv

/-- Once the full original model supplies its bijective rows and their
literal affine action, the same original fixed kernel lies in this state. -/
theorem kernel_le {H : Type} [Group H] (row : Fin 128 → H)
    (hrow : Function.Bijective row) (rho : Representation (ZMod 2) H V)
    (hact : ∀ i, rho (row i) = rowAction i)
    (D : Subgroup H) (hD : 16 < Nat.card D) (K : Submodule (ZMod 2) V)
    (hfixed : ∀ d : D, ∀ v ∈ K, rho (d : H) v - v ∈ radical.space) :
    K ≤ state.space := by
  apply submodule_le_of_small_stabilizer_rows row hrow rho state.space radical.space K 16
    _ D hD hfixed
  intro v hv
  simpa only [hact] using! count_bound v hv

end SymmetricSubgroupAsymptotics.BinarySplitRegular46FullConstantStabilizer
