/-
Selected generic proof bodies from AxiomMath/CFSG, commit
69cb972f587a3ecc035e092253167ff2e303c962,
CFSG/RankThree/PartTwo/Census/Carrier/SpinDOdd.lean.
Apache 2.0. No D model or D fixed-point theorem is imported or copied.
-/
module

public import TauCeti.GroupTheory.DerivedCentralQuotient
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Center

public noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiDerivedCentralKernelComparison
open TauCeti
open scoped commutatorElement

section CentralKernel

variable {G : Type*} [Group G]

theorem commutatorElement_mul_right_of_mem_center {x a b : G}
    (hb : ⁅x, b⁆ ∈ Subgroup.center G) : ⁅x, a * b⁆ = ⁅x, b⁆ * ⁅x, a⁆ := by
  have hc := Subgroup.mem_center_iff.mp hb
  calc ⁅x, a * b⁆ = (x * a * x⁻¹) * ⁅x, b⁆ * a⁻¹ := by
        simp only [commutatorElement_def]
        group
    _ = ⁅x, b⁆ * (x * a * x⁻¹) * a⁻¹ := by rw [hc (x * a * x⁻¹)]
    _ = ⁅x, b⁆ * ⁅x, a⁆ := by
        simp only [commutatorElement_def]
        group

theorem commutator_le_centralizer_of_mem_center (P : Subgroup G) {x : G}
    (hx : ∀ y ∈ P, ⁅x, y⁆ ∈ Subgroup.center G) : ⁅P, P⁆ ≤ Subgroup.centralizer {x} := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have hmul : ∀ {y z : G}, z ∈ P → ⁅x, y * z⁆ = ⁅x, z⁆ * ⁅x, y⁆ := fun hz =>
    commutatorElement_mul_right_of_mem_center (hx _ hz)
  have hinv : ∀ {y : G}, y ∈ P → ⁅x, y⁻¹⁆ = ⁅x, y⁆⁻¹ := fun {y} hy => by
    have h := hmul (y := y) (inv_mem hy)
    rw [mul_inv_cancel, commutatorElement_one_right] at h
    exact (eq_inv_of_mul_eq_one_left h.symm)
  have hcomm : ∀ {y z : G}, y ∈ P → z ∈ P → ⁅x, y⁆ * ⁅x, z⁆ = ⁅x, z⁆ * ⁅x, y⁆ :=
    fun {_ z} hy _ => (Subgroup.mem_center_iff.mp (hx _ hy) ⁅x, z⁆).symm
  have key : ⁅x, ⁅a, b⁆⁆ = 1 := by
    rw [commutatorElement_def a b, hmul (inv_mem hb), hmul (inv_mem ha), hmul hb, hinv ha,
      hinv hb]
    have h1 := hcomm ha hb
    calc ⁅x, b⁆⁻¹ * (⁅x, a⁆⁻¹ * (⁅x, b⁆ * ⁅x, a⁆))
        = ⁅x, b⁆⁻¹ * (⁅x, a⁆⁻¹ * (⁅x, a⁆ * ⁅x, b⁆)) := by rw [h1]
      _ = 1 := by group
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact ((commutatorElement_eq_one_iff_mul_comm).mp key).symm

def dcqEquivOfCentralKernel {H M : Type*} [Group H] [Group M] (ψ : H →* M)
    (hker : ψ.ker ≤ Subgroup.center H) {Ω : Subgroup M} (h : ⁅ψ.range, ψ.range⁆ = Ω)
    (hperf : ⁅Ω, Ω⁆ = Ω) : DerivedCentralQuotient H ≃* ↥Ω ⧸ Subgroup.center ↥Ω := by
  have hmap : (_root_.commutator H).map ψ = Ω := by
    rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top, h]
  have hmem : ∀ x : _root_.commutator H, ψ x ∈ Ω := fun x => hmap ▸ ⟨x, x.2, rfl⟩
  let ψP : _root_.commutator H →* Ω := (ψ.comp (_root_.commutator H).subtype).codRestrict Ω hmem
  have hsurj : Function.Surjective ψP := by
    rintro ⟨y, hy⟩
    rw [← hmap] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let f : _root_.commutator H →* ↥Ω ⧸ Subgroup.center ↥Ω :=
    (QuotientGroup.mk' (Subgroup.center ↥Ω)).comp ψP
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp hsurj
  have hkerf : Subgroup.center (_root_.commutator H) = f.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    constructor
    · intro hx
      rw [Subgroup.mem_center_iff]
      intro ω
      obtain ⟨y, rfl⟩ := hsurj ω
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx y]
    · intro hx
      have hcom : ∀ y ∈ _root_.commutator H, ⁅(x : H), y⁆ ∈ Subgroup.center H := by
        intro y hy
        apply hker
        rw [MonoidHom.mem_ker, map_commutatorElement]
        have h1 := Subgroup.mem_center_iff.mp hx (ψP ⟨y, hy⟩)
        have h2 : ψ (x : H) * ψ y = ψ y * ψ (x : H) :=
          (congrArg Subtype.val h1).symm
        exact (commutatorElement_eq_one_iff_mul_comm).mpr h2
      have hcent := commutator_le_centralizer_of_mem_center (_root_.commutator H) hcom
      rw [Subgroup.mem_center_iff]
      intro y
      have hy' : ψ (y : H) ∈ (⁅_root_.commutator H, _root_.commutator H⁆).map ψ := by
        rw [Subgroup.map_commutator, hmap, hperf]
        exact hmem y
      obtain ⟨y', hy'm, hy'e⟩ := hy'
      have hz : y'⁻¹ * (y : H) ∈ Subgroup.center H := by
        apply hker
        rw [MonoidHom.mem_ker, map_mul, map_inv, hy'e, inv_mul_cancel]
      have hxy' : (x : H) * y' = y' * (x : H) :=
        ((Subgroup.mem_centralizer_singleton_iff).mp (hcent hy'm)).symm
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      calc (y : H) * (x : H) = y' * (y'⁻¹ * (y : H)) * (x : H) := by group
        _ = y' * ((x : H) * (y'⁻¹ * (y : H))) := by
            rw [mul_assoc, (Subgroup.mem_center_iff.mp hz (x : H))]
        _ = (x : H) * (y : H) := by
            rw [← mul_assoc, ← hxy', mul_assoc, ← mul_assoc y', mul_inv_cancel, one_mul]
  exact (QuotientGroup.quotientMulEquivOfEq hkerf).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)

end CentralKernel

end SymmetricSubgroupAsymptotics.TauCetiDerivedCentralKernelComparison
