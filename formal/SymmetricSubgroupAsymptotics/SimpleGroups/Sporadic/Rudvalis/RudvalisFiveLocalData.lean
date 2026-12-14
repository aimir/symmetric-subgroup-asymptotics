import Certificates.Data.CFSGNative.SectionRank.Local
import Certificates.Data.CFSGNative.SectionRank.RuLocal

/-! A program for a subgroup `5^(1+2)` of Ru and an element of order 8 that normalizes it and fixes no line of the quotient by
the centre. The first part is AxiomMath's program `ruSylow5Data`. -/
set_option autoImplicit false
namespace SymmetricSubgroupAsymptotics.RudvalisFiveLocal

def data : CFSG.SectionRank.Native.CubData where
  seedA := ""
  seedB := ""
  nregs := 90
  prog := [
      .mul 0 1 2, .mul 2 1 3, .mul 2 3 4, .mul 3 4 5, .mul 5 4 6, .mul 6 6 7, .mul 5 7 8, .mul 4 8 9,
      .mul 5 5 10, .mul 10 10 11, .mul 11 9 12, .mul 12 12 13, .mul 2 4 14, .pow 6 14 15, .mul 14 4 16, .pow 10 16 17,
      .mul 15 17 18, .pow 25 18 19, .mul 19 13 20, .mul 20 18 21, .pow 3 21 22, .pow 1 0 23, .mul 22 23 24, .mul 24 22 25,
      .mul 25 23 26, .mul 26 22 27, .mul 0 21 28, .mul 28 21 29, .mul 29 23 30, .mul 30 22 31, .mul 23 21 32, .mul 32 0 33,
      .mul 33 21 34, .pow 4 27 35, .pow 4 31 36, .mul 34 34 37, .mul 0 1 38, .mul 38 0 39, .mul 39 1 40, .mul 40 0 41,
      .mul 41 1 42, .mul 42 0 43, .mul 43 1 44, .mul 44 0 45, .mul 45 1 46, .pow 12 46 47, .mul 37 47 48, .mul 48 37 49,
      .mul 49 46 50, .mul 46 50 51, .mul 51 50 52, .mul 52 50 53, .pow 3 1 54, .mul 0 54 55, .mul 55 0 56, .mul 56 54 57,
      .mul 57 0 58, .mul 58 1 59, .pow 28 59 60, .mul 37 60 61, .mul 61 37 62, .mul 62 59 63, .mul 63 63 64, .pow 19 53 65,
      .mul 64 65 66, .mul 66 65 67, .mul 67 65 68, .mul 68 65 69, .mul 69 64 70, .mul 70 53 71, .mul 71 64 72, .mul 72 53 73,
      .mul 73 53 74, .mul 74 64 75, .mul 75 53 76, .mul 76 53 77, .mul 77 53 78, .pow 7 78 79, .mul 79 65 80, .mul 80 65 81,
      .mul 81 64 82, .mul 82 53 83, .mul 83 53 84, .mul 84 53 85, .mul 85 64 86, .mul 86 53 87, .mul 87 64 88, .mul 88 65 89]
  rx := 35
  ry := 36
  rh := 89
  r := 5
  oh := 8
  a := 0
  b := 1
  c := 3
  d := 0
  k := 2
  l := 4
  μ := 2
  t := 0

end SymmetricSubgroupAsymptotics.RudvalisFiveLocal
