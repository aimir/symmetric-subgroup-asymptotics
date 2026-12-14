import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Rudvalis.UpstreamRuMatrixSeeds
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.ActualNativeModeOneMatrixEquivalence
import SymmetricSubgroupAsymptotics.External.CFSG.Models.MatrixGroups.Ru
import Certificates.Kernel.VecCert.RuBound

/-! The exact old Ru matrix model and the actual pinned native Ru model, by the method of
`CoThreeActualNativeMatrixEquivalence`.
The generic finite-monoid theorem supplies the unit/subgroup comparison. Both seed matrices are
compared entry by entry with the old model's rows, through AxiomMath's byte decoding of the seeds.
No order, simplicity, generator recovery or recognition premise occurs. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.RuActualNativeMatrixEquivalence
open CFSG.Blueprint.NativeSporadic UpstreamRuMatrixSeeds

/-! The native Ru seeds pad every row with spaces, which makes decoding them as text too deep
for the kernel. AxiomMath's `RuBound` decodes them byte by byte into packed numbers `RW 1` and
`RW 2`, one 6-bit field per entry; we compare those fields with the old model's rows. -/

private theorem first_entries : ∀ i : Fin 28, ∀ j : Fin 28,
    CFSG.KD.OrdRu.RW 1 / 2 ^ (168 * i.val + 6 * j.val) % 2 ^ 6 =
      ActualNativeModeOneMatrixEquivalence.nativeEntry
        CFSG.Models.MatrixGroups.Ru.rows1 i.val j.val := by
  decide +kernel

private theorem second_entries : ∀ i : Fin 28, ∀ j : Fin 28,
    CFSG.KD.OrdRu.RW 2 / 2 ^ (168 * i.val + 6 * j.val) % 2 ^ 6 =
      ActualNativeModeOneMatrixEquivalence.nativeEntry
        CFSG.Models.MatrixGroups.Ru.rows2 i.val j.val := by
  decide +kernel

theorem first_seed_matrix : decode 2 28 1 firstSeed =
    CFSG.Models.MatrixData.matrix 2 28 CFSG.Models.MatrixGroups.Ru.rows1 := by
  have h : decode 2 28 1 firstSeed = CFSG.KS.Ord.ordMat 2 28 6 168 (CFSG.KD.OrdRu.RW 1) :=
    CertificateChecks.KernelVec.RuBound.mA_eq
  rw [h]
  funext i j
  exact congrArg (Nat.cast : ℕ → ZMod 2) (first_entries i j)

theorem second_seed_matrix : decode 2 28 1 secondSeed =
    CFSG.Models.MatrixData.matrix 2 28 CFSG.Models.MatrixGroups.Ru.rows2 := by
  have h : decode 2 28 1 secondSeed = CFSG.KS.Ord.ordMat 2 28 6 168 (CFSG.KD.OrdRu.RW 2) :=
    CertificateChecks.KernelVec.RuBound.mB_eq
  rw [h]
  funext i j
  exact congrArg (Nat.cast : ℕ → ZMod 2) (second_entries i j)

def nativeToOld : Ru ≃* CFSG.Models.MatrixGroups.Ru.Model :=
  toLiteral.trans
    (MatrixSeedMonoidUnitsEquivalence.equiv_of_decoded_eq 2 28
      CFSG.Models.MatrixGroups.Ru.rows1 CFSG.Models.MatrixGroups.Ru.rows2
      (decode 2 28 1 firstSeed) (decode 2 28 1 secondSeed)
      first_seed_matrix second_seed_matrix)

end SymmetricSubgroupAsymptotics.RuActualNativeMatrixEquivalence
