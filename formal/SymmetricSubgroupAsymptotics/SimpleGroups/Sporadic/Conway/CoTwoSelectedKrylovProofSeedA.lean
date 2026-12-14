import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.CoTwoSelectedKrylovData

set_option maxRecDepth 4096
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov

private def seedACachedEntries : List ℕ := [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1]

private theorem seedAParsed :
    (((CFSG.Sporadic.Co2.Native.seedA).toList.dropWhile (· != '\n')).drop 1 |>.filter
      (fun c => !CFSG.Blueprint.NativeSporadic.asciiWhitespace c)).map
      (fun c => if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat else 0) = seedACachedEntries := by
  decide +kernel

private theorem seedA_eq_cached_row00 :
    (m0 : M) (0 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (0 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row01 :
    (m0 : M) (1 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (1 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row02 :
    (m0 : M) (2 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (2 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row03 :
    (m0 : M) (3 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (3 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row04 :
    (m0 : M) (4 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (4 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row05 :
    (m0 : M) (5 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (5 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row06 :
    (m0 : M) (6 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (6 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row07 :
    (m0 : M) (7 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (7 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row08 :
    (m0 : M) (8 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (8 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row09 :
    (m0 : M) (9 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (9 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row10 :
    (m0 : M) (10 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (10 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row11 :
    (m0 : M) (11 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (11 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row12 :
    (m0 : M) (12 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (12 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row13 :
    (m0 : M) (13 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (13 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row14 :
    (m0 : M) (14 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (14 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row15 :
    (m0 : M) (15 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (15 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row16 :
    (m0 : M) (16 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (16 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row17 :
    (m0 : M) (17 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (17 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row18 :
    (m0 : M) (18 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (18 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row19 :
    (m0 : M) (19 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (19 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row20 :
    (m0 : M) (20 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (20 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
private theorem seedA_eq_cached_row21 :
    (m0 : M) (21 : Fin 22) =
      (fun i j : Fin 22 => (seedACachedEntries[i.val * 22 + j.val]?.getD 0 : ZMod 2))
        (21 : Fin 22) := by
  funext j
  fin_cases j <;> decide +kernel
theorem seedA_eq : m0 = CFSG.Blueprint.NativeSporadic.decode 2 22 1 CFSG.Sporadic.Co2.Native.seedA := by
  unfold CFSG.Blueprint.NativeSporadic.decode
  change m0 = (fun i j : Fin 22 =>
    (((((CFSG.Sporadic.Co2.Native.seedA).toList.dropWhile (· != '\n')).drop 1 |>.filter
      (fun c => !CFSG.Blueprint.NativeSporadic.asciiWhitespace c)).map
      (fun c => if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat else 0))[i.val * 22 + j.val]?.getD 0 : ZMod 2))
  rw [seedAParsed]
  funext i
  fin_cases i
  · exact seedA_eq_cached_row00
  · exact seedA_eq_cached_row01
  · exact seedA_eq_cached_row02
  · exact seedA_eq_cached_row03
  · exact seedA_eq_cached_row04
  · exact seedA_eq_cached_row05
  · exact seedA_eq_cached_row06
  · exact seedA_eq_cached_row07
  · exact seedA_eq_cached_row08
  · exact seedA_eq_cached_row09
  · exact seedA_eq_cached_row10
  · exact seedA_eq_cached_row11
  · exact seedA_eq_cached_row12
  · exact seedA_eq_cached_row13
  · exact seedA_eq_cached_row14
  · exact seedA_eq_cached_row15
  · exact seedA_eq_cached_row16
  · exact seedA_eq_cached_row17
  · exact seedA_eq_cached_row18
  · exact seedA_eq_cached_row19
  · exact seedA_eq_cached_row20
  · exact seedA_eq_cached_row21
end SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
