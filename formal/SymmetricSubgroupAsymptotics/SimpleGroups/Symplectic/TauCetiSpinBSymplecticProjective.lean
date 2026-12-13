/-
Copyright (c) 2026 The AxiomMath and Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE files.

Selected proof bodies from AxiomMath/CFSG 69cb972f587a3ecc035e092253167ff2e303c962:
Carrier/SpinBBridge.lean (fixed-field square roots, spin fixed points and even B),
SQTK/TypeB2Carrier.lean (rank-two spin/Frobenius conjugacy), and
Adapters/TypeALinearCandidate.lean (perfect derived/full-centre comparison).
The catalogue corollaries and their census/B1/SQTK imports are omitted.
-/
module

public import CFSG.RankThree.PartTwo.Census.Carrier.SpinBPoints
public import CFSG.ClassicalGroups.Symplectic.Perfect
public import TauCeti.Algebra.Lie.Orthogonal.TypeB.SpinCarrier.FixedPoints
public import TauCeti.Algebra.Lie.Symplectic.StandardCarrier.FixedPoints
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.SpinAgreement
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.GraphTwisted
import all TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Basic
import all TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.Basic
import all TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.SpinAgreement
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius
import all TauCeti.Algebra.CharP.Frobenius.Fixed

public section
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiSpinBSymplecticProjective
open TauCeti

def derivedCentralQuotientEquivCenterQuotient
    (G : Type*) [Group G] [Group.IsPerfect G] :
    DerivedCentralQuotient G ≃* G ⧸ Subgroup.center G := by
  let e : ↥(commutator G) ≃* G :=
    (MulEquiv.subgroupCongr Group.IsPerfect.commutator_eq_top).trans Subgroup.topEquiv
  exact QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)

theorem exists_mul_self_eq_frobeniusFixedSubfield {A : Type} [Field A] [ExpChar A 2]
    {k : ℕ} (hk : 0 < k) (c : ↥(frobeniusFixedSubfield A 2 k)) :
    ∃ u : ↥(frobeniusFixedSubfield A 2 k), u * u = c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have hc : (c : A) ^ 2 ^ (0 + j + 1) = c := (mem_frobeniusFixedSubfield).1 c.2
  refine ⟨c ^ 2 ^ j, Subtype.ext ?_⟩
  rw [Subfield.coe_mul, SubmonoidClass.coe_pow, ← pow_add, ← two_mul, ← pow_succ']
  simpa using hc

def spinBFixedEquiv (n p k : ℕ) [Fact p.Prime] (A : Type) [Field A] [CharP A p]
    (hp : p = 2) (hk : 0 < k) :
    ↥(fixedSubgroup (TypeBSpinCarrier.frobenius n p k A)) ≃*
      GLSymplecticFin (n + 1) ↥(frobeniusFixedSubfield A p k) := by
  subst hp
  have h2 : (2 : ↥(frobeniusFixedSubfield A 2 k)) = 0 := by
    have h := CharP.cast_eq_zero (↥(frobeniusFixedSubfield A 2 k)) 2
    rwa [Nat.cast_ofNat] at h
  exact (TypeBSpinCarrier.pointsMulEquivFixedSubgroupFrobenius n 2 k A).symm.trans
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.pointsEquivSp n h2
      (exists_mul_self_eq_frobeniusFixedSubfield hk))

def spStdFixedEquiv (n p k : ℕ) [Fact p.Prime] (A : Type) [Field A] [CharP A p] :
    ↥(fixedSubgroup (SpStd.frobenius n p k A)) ≃*
      GLSymplecticFin (n + 1) ↥(frobeniusFixedSubfield A p k) :=
  (SpStd.pointsMulEquivFixedSubgroupFrobenius n p k A).symm.trans
    (SpStd.pointsMulEquivGLSymplecticFin n ↥(frobeniusFixedSubfield A p k))

def typeB2EquivClassicalProjective (q : PrimePower) (hv : (LieTypeIndex.B 2 q).Valid) :
    ValidLieTypeIndex.Group (⟨.B 2 q,hv⟩ : ValidLieTypeIndex) ≃*
      GLSymplecticFin 2 ↥(ValidLieTypeIndex.fixedField ⟨.B 2 q,hv⟩) ⧸
        Subgroup.center (GLSymplecticFin 2 ↥(ValidLieTypeIndex.fixedField ⟨.B 2 q,hv⟩)) := by
  let d : TypeB2LieIndex := TypeB2LieIndex.of q hv
  have hψ : (d.spinEquivCarrier : d.toTypeBLieIndex.AmbientGroup →* d.1.AmbientGroup).comp
        d.toTypeBLieIndex.steinberg =
      d.1.frobenius.comp
        (d.spinEquivCarrier : d.toTypeBLieIndex.AmbientGroup →* d.1.AmbientGroup) :=
    MonoidHom.ext fun g => d.spinEquivCarrier_frobenius g
  have h4 : 4 ≤ Nat.card ↥(ValidLieTypeIndex.fixedField ⟨.B 2 q,hv⟩) := by
    rw [ValidLieTypeIndex.card_fixedField]
    exact d.four_le_fieldOrder
  have h4raw : 4 ≤ Nat.card ↥(frobeniusFixedSubfield
      (ValidLieTypeIndex.Closure ⟨.B 2 q,hv⟩)
      (ValidLieTypeIndex.characteristic ⟨.B 2 q,hv⟩)
      (ValidLieTypeIndex.fieldExponent ⟨.B 2 q,hv⟩)) := by
    rw [← ValidLieTypeIndex.fixedField_def (⟨.B 2 q,hv⟩ : ValidLieTypeIndex)]
    exact h4
  letI : Group.IsPerfect (GLSymplecticFin (1 + 1) ↥(frobeniusFixedSubfield
      (ValidLieTypeIndex.Closure ⟨.B 2 q,hv⟩)
      (ValidLieTypeIndex.characteristic ⟨.B 2 q,hv⟩)
      (ValidLieTypeIndex.fieldExponent ⟨.B 2 q,hv⟩))) :=
    CFSG.ClassicalGroups.Symplectic.isPerfect_GLSymplecticFin _ (1 + 1)
      (Or.inl (Or.inr h4raw))
  exact (FixedPointCandidate.congr d.spinEquivCarrier hψ).trans
    ((DerivedCentralQuotient.congr (spStdFixedEquiv 1
      (ValidLieTypeIndex.characteristic ⟨.B 2 q,hv⟩)
      (ValidLieTypeIndex.fieldExponent ⟨.B 2 q,hv⟩)
      (ValidLieTypeIndex.Closure ⟨.B 2 q,hv⟩))).trans
        (derivedCentralQuotientEquivCenterQuotient _))

def typeBEvenEquivClassicalProjective (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) (hp : q.p = 2) (hr : 3 ≤ r) :
    ValidLieTypeIndex.Group (⟨.B r q,hv⟩ : ValidLieTypeIndex) ≃*
      GLSymplecticFin r ↥(ValidLieTypeIndex.fixedField ⟨.B r q,hv⟩) ⧸
        Subgroup.center (GLSymplecticFin r ↥(ValidLieTypeIndex.fixedField ⟨.B r q,hv⟩)) := by
  cases r with
  | zero => exact absurd hr (by omega)
  | succ m =>
    letI : Group.IsPerfect (GLSymplecticFin (m + 1)
        ↥(frobeniusFixedSubfield (ValidLieTypeIndex.Closure ⟨.B (m + 1) q,hv⟩)
          (ValidLieTypeIndex.characteristic ⟨.B (m + 1) q,hv⟩)
          (ValidLieTypeIndex.fieldExponent ⟨.B (m + 1) q,hv⟩))) :=
      ⟨CFSG.ClassicalGroups.Symplectic.commutator_GLSymplecticFin_eq_top_of_three_le _ _ hr⟩
    exact (DerivedCentralQuotient.congr (spinBFixedEquiv m
      (ValidLieTypeIndex.characteristic ⟨.B (m + 1) q,hv⟩)
      (ValidLieTypeIndex.fieldExponent ⟨.B (m + 1) q,hv⟩)
      (ValidLieTypeIndex.Closure ⟨.B (m + 1) q,hv⟩)
      ((show ValidLieTypeIndex.characteristic ⟨.B (m + 1) q,hv⟩ = q.p from
        LieTypeIndex.characteristic_B (m + 1) q).trans hp)
      ((show ValidLieTypeIndex.fieldExponent ⟨.B (m + 1) q,hv⟩ = q.exponent from
        LieTypeIndex.fieldExponent_B (m + 1) q) ▸ q.exponent_pos))).trans
      (derivedCentralQuotientEquivCenterQuotient _)

def fixedFieldEquiv (d : ValidLieTypeIndex) :
    ↥d.fixedField ≃+* GaloisField d.characteristic d.fieldExponent :=
  d.galoisFieldEquivFixedField.symm

end SymmetricSubgroupAsymptotics.TauCetiSpinBSymplecticProjective
