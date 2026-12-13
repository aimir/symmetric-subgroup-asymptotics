module

public import Certificates.Kernel.VecCert.SlpChain
public import Certificates.Kernel.Sporadic.RawGen
public import Certificates.Data.CFSGNative.Co3.Data
public import CFSG.Certificates.Kernel.Orders.Co3.RelsBind
public import CFSG.Certificates.Kernel.Bounds.Co3Alt.Binding
public import CFSG.Certificates.Kernel.Orders.Co3.GensBind
public import CFSG.Certificates.Kernel.Orders.Co3.Checks.R
public import CFSG.Certificates.Kernel.Orders.Co3.Checks.H
public import CFSG.Certificates.Kernel.Orders.Co3.Checks.D
public import CFSG.Certificates.Kernel.Orders.Co3.Checks.K
public import CFSG.Certificates.Kernel.Orders.Co3.Data.Pay
public import CFSG.Perm.ChainSpec
public import CFSG.Sporadic.Presentation.Common
public import CFSG.Sporadic.Th.F2Spec
public import Certificates.Kernel.VecCert.Co3Bound
public import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.VecHomWithImages
public section
namespace SymmetricSubgroupAsymptotics.Co3ExplicitHom
open CFSG.KC.Ord CFSG.KS.Ord CFSG.Sporadic.SmallF2 CFSG.KD.OrdCo3 CertificateChecks.KernelVec
  CertificateChecks.KernelVec.Co3Bound

theorem le_range_with_images : ∃ φ : TauCeti.Sporadic.co3Presentation.Group →*
      GL (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d) (ZMod 2),
    J CFSG.Sporadic.Co3.Native.co3Data ≤ φ.range ∧
    ∀ i (hi : i < 7),
      (φ (CFSG.Sporadic.Bridge.presGen TauCeti.Sporadic.co3Presentation i) :
        Matrix (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d)
          (Fin (CFSG.Sporadic.Co3.Native.co3Data ()).d) (ZMod 2)) =
        ordMat 2 22 6 132 (RH (i + 1)) := by
  have hab := (andB_iff _ _).1 hAB
  have hab1 := (andB_iff _ _).1 hab.1
  have hab2 := (andB_iff _ _).1 hab.2
  have hA := (andB_iff _ _).1 hab1.1
  have hB := (andB_iff _ _).1 hab1.2
  have hre : TauCeti.Sporadic.co3Presentation.relatorLetters = rels := by
    rw [CFSG.KBRoute.Co3Alt.rels_eq, rels_eq]
  exact le_range_of_hom_with_images _ TauCeti.Sporadic.co3Presentation (hnb := rfl) consts hre gens_eq
    hroots hinv relB hr regs (lt_of_blt hA.1) (lt_of_blt hA.2)
    (lt_of_blt hB.1) (lt_of_blt hB.2) (Nat.eq_of_beq_eq_true hab2.1)
    (Nat.eq_of_beq_eq_true hab2.2) mA_eq mB_eq

end SymmetricSubgroupAsymptotics.Co3ExplicitHom
