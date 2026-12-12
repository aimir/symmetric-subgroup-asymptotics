import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.ModeOneSeedRows
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0000
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0001
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0002
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0003
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0004
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0005
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0006
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0007
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0008
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0009
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0010
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0011
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0012
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0013
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0014
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0015
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0016
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0017
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0018
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0019
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0020
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0021
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0022
import SymmetricSubgroupAsymptotics.Co1SecondStreamSplice0023
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.Co1SecondCheckedRowsMatrixSpliced
open ModeOneSeedRows ActualNativeModeOneMatrixEquivalence UpstreamCoOneMatrixSeeds
def suffixRows24 : List String := []
def suffixRows23 : List String := Co1SecondRow0023.literal :: suffixRows24
def suffixRows22 : List String := Co1SecondRow0022.literal :: suffixRows23
def suffixRows21 : List String := Co1SecondRow0021.literal :: suffixRows22
def suffixRows20 : List String := Co1SecondRow0020.literal :: suffixRows21
def suffixRows19 : List String := Co1SecondRow0019.literal :: suffixRows20
def suffixRows18 : List String := Co1SecondRow0018.literal :: suffixRows19
def suffixRows17 : List String := Co1SecondRow0017.literal :: suffixRows18
def suffixRows16 : List String := Co1SecondRow0016.literal :: suffixRows17
def suffixRows15 : List String := Co1SecondRow0015.literal :: suffixRows16
def suffixRows14 : List String := Co1SecondRow0014.literal :: suffixRows15
def suffixRows13 : List String := Co1SecondRow0013.literal :: suffixRows14
def suffixRows12 : List String := Co1SecondRow0012.literal :: suffixRows13
def suffixRows11 : List String := Co1SecondRow0011.literal :: suffixRows12
def suffixRows10 : List String := Co1SecondRow0010.literal :: suffixRows11
def suffixRows9 : List String := Co1SecondRow0009.literal :: suffixRows10
def suffixRows8 : List String := Co1SecondRow0008.literal :: suffixRows9
def suffixRows7 : List String := Co1SecondRow0007.literal :: suffixRows8
def suffixRows6 : List String := Co1SecondRow0006.literal :: suffixRows7
def suffixRows5 : List String := Co1SecondRow0005.literal :: suffixRows6
def suffixRows4 : List String := Co1SecondRow0004.literal :: suffixRows5
def suffixRows3 : List String := Co1SecondRow0003.literal :: suffixRows4
def suffixRows2 : List String := Co1SecondRow0002.literal :: suffixRows3
def suffixRows1 : List String := Co1SecondRow0001.literal :: suffixRows2
def suffixRows0 : List String := Co1SecondRow0000.literal :: suffixRows1
theorem suffix24 : Co1SecondStreamSplice0023.tail = rowStream suffixRows24 := by rfl
theorem suffix23 : Co1SecondStreamSplice0023.suffix = rowStream suffixRows23 := by
  calc
    Co1SecondStreamSplice0023.suffix = Co1SecondRow0023.literal ++ "\n" ++ Co1SecondStreamSplice0023.tail := Co1SecondStreamSplice0023.step
    _ = Co1SecondRow0023.literal ++ "\n" ++ rowStream suffixRows24 :=
      congrArg (fun t : String => Co1SecondRow0023.literal ++ "\n" ++ t) suffix24
    _ = rowStream suffixRows23 := rfl
theorem suffix22 : Co1SecondStreamSplice0022.suffix = rowStream suffixRows22 := by
  calc
    Co1SecondStreamSplice0022.suffix = Co1SecondRow0022.literal ++ "\n" ++ Co1SecondStreamSplice0022.tail := Co1SecondStreamSplice0022.step
    _ = Co1SecondRow0022.literal ++ "\n" ++ rowStream suffixRows23 :=
      congrArg (fun t : String => Co1SecondRow0022.literal ++ "\n" ++ t) suffix23
    _ = rowStream suffixRows22 := rfl
theorem suffix21 : Co1SecondStreamSplice0021.suffix = rowStream suffixRows21 := by
  calc
    Co1SecondStreamSplice0021.suffix = Co1SecondRow0021.literal ++ "\n" ++ Co1SecondStreamSplice0021.tail := Co1SecondStreamSplice0021.step
    _ = Co1SecondRow0021.literal ++ "\n" ++ rowStream suffixRows22 :=
      congrArg (fun t : String => Co1SecondRow0021.literal ++ "\n" ++ t) suffix22
    _ = rowStream suffixRows21 := rfl
theorem suffix20 : Co1SecondStreamSplice0020.suffix = rowStream suffixRows20 := by
  calc
    Co1SecondStreamSplice0020.suffix = Co1SecondRow0020.literal ++ "\n" ++ Co1SecondStreamSplice0020.tail := Co1SecondStreamSplice0020.step
    _ = Co1SecondRow0020.literal ++ "\n" ++ rowStream suffixRows21 :=
      congrArg (fun t : String => Co1SecondRow0020.literal ++ "\n" ++ t) suffix21
    _ = rowStream suffixRows20 := rfl
theorem suffix19 : Co1SecondStreamSplice0019.suffix = rowStream suffixRows19 := by
  calc
    Co1SecondStreamSplice0019.suffix = Co1SecondRow0019.literal ++ "\n" ++ Co1SecondStreamSplice0019.tail := Co1SecondStreamSplice0019.step
    _ = Co1SecondRow0019.literal ++ "\n" ++ rowStream suffixRows20 :=
      congrArg (fun t : String => Co1SecondRow0019.literal ++ "\n" ++ t) suffix20
    _ = rowStream suffixRows19 := rfl
theorem suffix18 : Co1SecondStreamSplice0018.suffix = rowStream suffixRows18 := by
  calc
    Co1SecondStreamSplice0018.suffix = Co1SecondRow0018.literal ++ "\n" ++ Co1SecondStreamSplice0018.tail := Co1SecondStreamSplice0018.step
    _ = Co1SecondRow0018.literal ++ "\n" ++ rowStream suffixRows19 :=
      congrArg (fun t : String => Co1SecondRow0018.literal ++ "\n" ++ t) suffix19
    _ = rowStream suffixRows18 := rfl
theorem suffix17 : Co1SecondStreamSplice0017.suffix = rowStream suffixRows17 := by
  calc
    Co1SecondStreamSplice0017.suffix = Co1SecondRow0017.literal ++ "\n" ++ Co1SecondStreamSplice0017.tail := Co1SecondStreamSplice0017.step
    _ = Co1SecondRow0017.literal ++ "\n" ++ rowStream suffixRows18 :=
      congrArg (fun t : String => Co1SecondRow0017.literal ++ "\n" ++ t) suffix18
    _ = rowStream suffixRows17 := rfl
theorem suffix16 : Co1SecondStreamSplice0016.suffix = rowStream suffixRows16 := by
  calc
    Co1SecondStreamSplice0016.suffix = Co1SecondRow0016.literal ++ "\n" ++ Co1SecondStreamSplice0016.tail := Co1SecondStreamSplice0016.step
    _ = Co1SecondRow0016.literal ++ "\n" ++ rowStream suffixRows17 :=
      congrArg (fun t : String => Co1SecondRow0016.literal ++ "\n" ++ t) suffix17
    _ = rowStream suffixRows16 := rfl
theorem suffix15 : Co1SecondStreamSplice0015.suffix = rowStream suffixRows15 := by
  calc
    Co1SecondStreamSplice0015.suffix = Co1SecondRow0015.literal ++ "\n" ++ Co1SecondStreamSplice0015.tail := Co1SecondStreamSplice0015.step
    _ = Co1SecondRow0015.literal ++ "\n" ++ rowStream suffixRows16 :=
      congrArg (fun t : String => Co1SecondRow0015.literal ++ "\n" ++ t) suffix16
    _ = rowStream suffixRows15 := rfl
theorem suffix14 : Co1SecondStreamSplice0014.suffix = rowStream suffixRows14 := by
  calc
    Co1SecondStreamSplice0014.suffix = Co1SecondRow0014.literal ++ "\n" ++ Co1SecondStreamSplice0014.tail := Co1SecondStreamSplice0014.step
    _ = Co1SecondRow0014.literal ++ "\n" ++ rowStream suffixRows15 :=
      congrArg (fun t : String => Co1SecondRow0014.literal ++ "\n" ++ t) suffix15
    _ = rowStream suffixRows14 := rfl
theorem suffix13 : Co1SecondStreamSplice0013.suffix = rowStream suffixRows13 := by
  calc
    Co1SecondStreamSplice0013.suffix = Co1SecondRow0013.literal ++ "\n" ++ Co1SecondStreamSplice0013.tail := Co1SecondStreamSplice0013.step
    _ = Co1SecondRow0013.literal ++ "\n" ++ rowStream suffixRows14 :=
      congrArg (fun t : String => Co1SecondRow0013.literal ++ "\n" ++ t) suffix14
    _ = rowStream suffixRows13 := rfl
theorem suffix12 : Co1SecondStreamSplice0012.suffix = rowStream suffixRows12 := by
  calc
    Co1SecondStreamSplice0012.suffix = Co1SecondRow0012.literal ++ "\n" ++ Co1SecondStreamSplice0012.tail := Co1SecondStreamSplice0012.step
    _ = Co1SecondRow0012.literal ++ "\n" ++ rowStream suffixRows13 :=
      congrArg (fun t : String => Co1SecondRow0012.literal ++ "\n" ++ t) suffix13
    _ = rowStream suffixRows12 := rfl
theorem suffix11 : Co1SecondStreamSplice0011.suffix = rowStream suffixRows11 := by
  calc
    Co1SecondStreamSplice0011.suffix = Co1SecondRow0011.literal ++ "\n" ++ Co1SecondStreamSplice0011.tail := Co1SecondStreamSplice0011.step
    _ = Co1SecondRow0011.literal ++ "\n" ++ rowStream suffixRows12 :=
      congrArg (fun t : String => Co1SecondRow0011.literal ++ "\n" ++ t) suffix12
    _ = rowStream suffixRows11 := rfl
theorem suffix10 : Co1SecondStreamSplice0010.suffix = rowStream suffixRows10 := by
  calc
    Co1SecondStreamSplice0010.suffix = Co1SecondRow0010.literal ++ "\n" ++ Co1SecondStreamSplice0010.tail := Co1SecondStreamSplice0010.step
    _ = Co1SecondRow0010.literal ++ "\n" ++ rowStream suffixRows11 :=
      congrArg (fun t : String => Co1SecondRow0010.literal ++ "\n" ++ t) suffix11
    _ = rowStream suffixRows10 := rfl
theorem suffix9 : Co1SecondStreamSplice0009.suffix = rowStream suffixRows9 := by
  calc
    Co1SecondStreamSplice0009.suffix = Co1SecondRow0009.literal ++ "\n" ++ Co1SecondStreamSplice0009.tail := Co1SecondStreamSplice0009.step
    _ = Co1SecondRow0009.literal ++ "\n" ++ rowStream suffixRows10 :=
      congrArg (fun t : String => Co1SecondRow0009.literal ++ "\n" ++ t) suffix10
    _ = rowStream suffixRows9 := rfl
theorem suffix8 : Co1SecondStreamSplice0008.suffix = rowStream suffixRows8 := by
  calc
    Co1SecondStreamSplice0008.suffix = Co1SecondRow0008.literal ++ "\n" ++ Co1SecondStreamSplice0008.tail := Co1SecondStreamSplice0008.step
    _ = Co1SecondRow0008.literal ++ "\n" ++ rowStream suffixRows9 :=
      congrArg (fun t : String => Co1SecondRow0008.literal ++ "\n" ++ t) suffix9
    _ = rowStream suffixRows8 := rfl
theorem suffix7 : Co1SecondStreamSplice0007.suffix = rowStream suffixRows7 := by
  calc
    Co1SecondStreamSplice0007.suffix = Co1SecondRow0007.literal ++ "\n" ++ Co1SecondStreamSplice0007.tail := Co1SecondStreamSplice0007.step
    _ = Co1SecondRow0007.literal ++ "\n" ++ rowStream suffixRows8 :=
      congrArg (fun t : String => Co1SecondRow0007.literal ++ "\n" ++ t) suffix8
    _ = rowStream suffixRows7 := rfl
theorem suffix6 : Co1SecondStreamSplice0006.suffix = rowStream suffixRows6 := by
  calc
    Co1SecondStreamSplice0006.suffix = Co1SecondRow0006.literal ++ "\n" ++ Co1SecondStreamSplice0006.tail := Co1SecondStreamSplice0006.step
    _ = Co1SecondRow0006.literal ++ "\n" ++ rowStream suffixRows7 :=
      congrArg (fun t : String => Co1SecondRow0006.literal ++ "\n" ++ t) suffix7
    _ = rowStream suffixRows6 := rfl
theorem suffix5 : Co1SecondStreamSplice0005.suffix = rowStream suffixRows5 := by
  calc
    Co1SecondStreamSplice0005.suffix = Co1SecondRow0005.literal ++ "\n" ++ Co1SecondStreamSplice0005.tail := Co1SecondStreamSplice0005.step
    _ = Co1SecondRow0005.literal ++ "\n" ++ rowStream suffixRows6 :=
      congrArg (fun t : String => Co1SecondRow0005.literal ++ "\n" ++ t) suffix6
    _ = rowStream suffixRows5 := rfl
theorem suffix4 : Co1SecondStreamSplice0004.suffix = rowStream suffixRows4 := by
  calc
    Co1SecondStreamSplice0004.suffix = Co1SecondRow0004.literal ++ "\n" ++ Co1SecondStreamSplice0004.tail := Co1SecondStreamSplice0004.step
    _ = Co1SecondRow0004.literal ++ "\n" ++ rowStream suffixRows5 :=
      congrArg (fun t : String => Co1SecondRow0004.literal ++ "\n" ++ t) suffix5
    _ = rowStream suffixRows4 := rfl
theorem suffix3 : Co1SecondStreamSplice0003.suffix = rowStream suffixRows3 := by
  calc
    Co1SecondStreamSplice0003.suffix = Co1SecondRow0003.literal ++ "\n" ++ Co1SecondStreamSplice0003.tail := Co1SecondStreamSplice0003.step
    _ = Co1SecondRow0003.literal ++ "\n" ++ rowStream suffixRows4 :=
      congrArg (fun t : String => Co1SecondRow0003.literal ++ "\n" ++ t) suffix4
    _ = rowStream suffixRows3 := rfl
theorem suffix2 : Co1SecondStreamSplice0002.suffix = rowStream suffixRows2 := by
  calc
    Co1SecondStreamSplice0002.suffix = Co1SecondRow0002.literal ++ "\n" ++ Co1SecondStreamSplice0002.tail := Co1SecondStreamSplice0002.step
    _ = Co1SecondRow0002.literal ++ "\n" ++ rowStream suffixRows3 :=
      congrArg (fun t : String => Co1SecondRow0002.literal ++ "\n" ++ t) suffix3
    _ = rowStream suffixRows2 := rfl
theorem suffix1 : Co1SecondStreamSplice0001.suffix = rowStream suffixRows1 := by
  calc
    Co1SecondStreamSplice0001.suffix = Co1SecondRow0001.literal ++ "\n" ++ Co1SecondStreamSplice0001.tail := Co1SecondStreamSplice0001.step
    _ = Co1SecondRow0001.literal ++ "\n" ++ rowStream suffixRows2 :=
      congrArg (fun t : String => Co1SecondRow0001.literal ++ "\n" ++ t) suffix2
    _ = rowStream suffixRows1 := rfl
def rowArray : Array String := #[Co1SecondRow0000.literal,Co1SecondRow0001.literal,Co1SecondRow0002.literal,Co1SecondRow0003.literal,Co1SecondRow0004.literal,Co1SecondRow0005.literal,Co1SecondRow0006.literal,Co1SecondRow0007.literal,Co1SecondRow0008.literal,Co1SecondRow0009.literal,Co1SecondRow0010.literal,Co1SecondRow0011.literal,Co1SecondRow0012.literal,Co1SecondRow0013.literal,Co1SecondRow0014.literal,Co1SecondRow0015.literal,Co1SecondRow0016.literal,Co1SecondRow0017.literal,Co1SecondRow0018.literal,Co1SecondRow0019.literal,Co1SecondRow0020.literal,Co1SecondRow0021.literal,Co1SecondRow0022.literal,Co1SecondRow0023.literal]
def literalRows (i : Fin 24) : String := rowArray[i.val]!
set_option maxRecDepth 65536 in
theorem row_refs : List.ofFn literalRows = suffixRows0 := by rfl
set_option maxRecDepth 8192 in
theorem decomposition : secondSeed = Co1SecondStreamSplice0000.header ++ "\n" ++ rowStream (List.ofFn literalRows) ++ "" := by
  rw [row_refs, String.append_empty]
  change secondSeed = Co1SecondStreamSplice0000.header ++ "\n" ++
    (Co1SecondRow0000.literal ++ "\n" ++ rowStream suffixRows1)
  have htail : Co1SecondStreamSplice0000.tail = rowStream suffixRows1 := suffix1
  exact Co1SecondStreamSplice0000.step.trans (by
    simpa only [String.append_assoc] using
      congrArg (fun t : String => Co1SecondStreamSplice0000.header ++ "\n" ++ (Co1SecondRow0000.literal ++ "\n") ++ t) htail)
set_option maxRecDepth 8192 in
theorem header_ok : ∀ c ∈ Co1SecondStreamSplice0000.header.toList, c ≠ '\n' := by
  have hn : '\n' ∉ Co1SecondStreamSplice0000.header.toList := by decide +kernel
  intro c hc h
  exact hn (h ▸ hc)
set_option maxRecDepth 65536 in
theorem row_equations (i : Fin 24) : ModeOneSeedStream.entries (literalRows i).toList =
    List.ofFn (fun j : Fin 24 => nativeEntry CFSG.Models.MatrixGroups.Co1.rows2 i.val j.val) := by
  fin_cases i
  · exact Co1SecondRow0000.row_eq
  · exact Co1SecondRow0001.row_eq
  · exact Co1SecondRow0002.row_eq
  · exact Co1SecondRow0003.row_eq
  · exact Co1SecondRow0004.row_eq
  · exact Co1SecondRow0005.row_eq
  · exact Co1SecondRow0006.row_eq
  · exact Co1SecondRow0007.row_eq
  · exact Co1SecondRow0008.row_eq
  · exact Co1SecondRow0009.row_eq
  · exact Co1SecondRow0010.row_eq
  · exact Co1SecondRow0011.row_eq
  · exact Co1SecondRow0012.row_eq
  · exact Co1SecondRow0013.row_eq
  · exact Co1SecondRow0014.row_eq
  · exact Co1SecondRow0015.row_eq
  · exact Co1SecondRow0016.row_eq
  · exact Co1SecondRow0017.row_eq
  · exact Co1SecondRow0018.row_eq
  · exact Co1SecondRow0019.row_eq
  · exact Co1SecondRow0020.row_eq
  · exact Co1SecondRow0021.row_eq
  · exact Co1SecondRow0022.row_eq
  · exact Co1SecondRow0023.row_eq
theorem matrix_eq : CFSG.Blueprint.NativeSporadic.decode 2 24 1 secondSeed =
    CFSG.Models.MatrixData.matrix 2 24 CFSG.Models.MatrixGroups.Co1.rows2 :=
  matrix_eq_of_rows 2 24 (by decide) secondSeed Co1SecondStreamSplice0000.header literalRows CFSG.Models.MatrixGroups.Co1.rows2
    decomposition header_ok row_equations
end SymmetricSubgroupAsymptotics.Co1SecondCheckedRowsMatrixSpliced
