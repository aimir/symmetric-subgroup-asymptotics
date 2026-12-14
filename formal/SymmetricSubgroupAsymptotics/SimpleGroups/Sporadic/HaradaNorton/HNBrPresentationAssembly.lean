module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrRecoveryChecks
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrRelatorDefs
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.HaradaNorton.HNBrRelatorsClosed
public import Certificates.Kernel.VecCert.HomBoundP
public import CFSG.Sporadic.HN.F5Group
public import CFSG.Certificates.Kernel.Orders.HN.RelsBind
public import CFSG.Certificates.Kernel.Bounds.HNAlt.RelsTC
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
public section

namespace SymmetricSubgroupAsymptotics.HNBrPresentationAssembly
open CFSG.KC.Ord CFSG.KS.Ord CFSG.Sporadic.F5 CFSG.KD.BrHN CertificateChecks.KernelVec
local notation "Dt" => CFSG.Sporadic.HN.Native.hnData

-- Closed once the selected exact RecoveryChecks6 provider has actually passed.
theorem regs : RegsInP 5 133 13 1729 229957 L H 5 RH 25 := by
  have h0 : RegsInP 5 133 13 1729 229957 L H 5 RH 6 :=
    regsIn_rootsP HNBrRecoveryChecks.hroots
  exact slpSeg_soundP (hnb := rfl) (by decide) HNBrNativeSeedCore.consts
    HNBrRecoveryChecks.hs h0

theorem gens_eq : TauCeti.Sporadic.hnPresentation.generatorCount = 5 := by
  simp [TauCeti.GroupPresentation.generatorCount, TauCeti.Sporadic.hnPresentation_generatorNames]

theorem literal_relators_eq :
    TauCeti.Sporadic.hnPresentation.relatorLetters = CFSG.KD.OrdHN.rels := by
  rw [CFSG.KC.HNA.rels_eq, CFSG.KD.OrdHN.rels_eq]

-- Finite certificate contract only: this hypothesis is NOT claimed closed here.
theorem hr_of_all
    (all : ∀ r < 19, HNBrRelatorDefs.relC r = true) :
    ∀ r < lenRels CFSG.KD.OrdHN.rels,
      relOK RH (mulR 5 13 1729 133 9 L H CM RM) CFSG.KD.OrdHN.rels 5 ONE r = true ∨
        ∃ s < r, relDupOK CFSG.KD.OrdHN.rels s r = true := by
  intro r hr
  have hn : lenRels CFSG.KD.OrdHN.rels = 19 := Nat.eq_of_beq_eq_true HNBrRecoveryChecks.relN
  rw [hn] at hr
  exact Or.inl (all r hr)

theorem le_range_of_all
    (all : ∀ r < 19, HNBrRelatorDefs.relC r = true) :
    ∃ φ : TauCeti.Sporadic.hnPresentation.Group →*
      GL (Fin (CFSG.Sporadic.HN.Native.hnData ()).d) (ZMod 5),
      J CFSG.Sporadic.HN.Native.hnData ≤ φ.range := by
  have hab := (andB_iff _ _).1 HNBrRecoveryChecks.hAB
  have hA := (andB_iff _ _).1 hab.1
  have hB := (andB_iff _ _).1 hab.2
  obtain ⟨φ, hφ⟩ := le_range_of_homP
    (d := (CFSG.Sporadic.HN.Native.hnData ()).d) TauCeti.Sporadic.hnPresentation (hnb := rfl)
    HNBrNativeSeedCore.consts literal_relators_eq gens_eq HNBrRecoveryChecks.hroots
    HNBrRecoveryChecks.hinv HNBrRecoveryChecks.relB (hr_of_all all) regs
    (Nat.blt_eq.mp hA.1) (Nat.blt_eq.mp hA.2)
    (Nat.blt_eq.mp hB.1) (Nat.blt_eq.mp hB.2)
    HNBrNativeSeedCore.mA_eq HNBrNativeSeedCore.mB_eq
  exact ⟨φ, closure_dite_le hφ⟩
end SymmetricSubgroupAsymptotics.HNBrPresentationAssembly

namespace SymmetricSubgroupAsymptotics.HNBrPresentationAssembly
theorem le_range :
    ∃ φ : TauCeti.Sporadic.hnPresentation.Group →*
      GL (Fin (CFSG.Sporadic.HN.Native.hnData ()).d) (ZMod 5),
      CFSG.Sporadic.F5.J CFSG.Sporadic.HN.Native.hnData ≤ φ.range :=
  le_range_of_all HNBrRelatorsClosed.all
end SymmetricSubgroupAsymptotics.HNBrPresentationAssembly
