import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.FinitePresentationConstructiveCosetLink
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Mathieu.FinitePresentationPositiveCosetCover
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.M12Relative12SelectedReplay
open FinitePresentationCosetLink
open FinitePresentationConstructiveCosetLink
private def hw0 : Word (Fin 2) := []
private def hw1 : Word (Fin 2) := [(0, true)]
private def hw2 : Word (Fin 2) := FreeGroup.invRev hw1
private def hw3 : Word (Fin 2) := [(1, true)]
private def hw4 : Word (Fin 2) := hw2 ++ hw3
private def hw5 : Word (Fin 2) := FreeGroup.invRev hw4
private def hw6 : Word (Fin 2) := FreeGroup.invRev hw5
private def hw8 : Word (Fin 2) := FreeGroup.invRev hw6
private def hw10 : Word (Fin 2) := hw0 ++ hw8
private def hw11 : Word (Fin 2) := FreeGroup.invRev hw10
private def hw12 : Word (Fin 2) := hw8 ++ hw11
private def hw13 : Word (Fin 2) := FreeGroup.invRev hw11
private def hw14 : Word (Fin 2) := hw13 ++ hw6
private def hw15 : Word (Fin 2) := FreeGroup.invRev hw13
private def hw17 : Word (Fin 2) := FreeGroup.invRev hw15
private def hw19 : Word (Fin 2) := hw0 ++ hw17
private def hw20 : Word (Fin 2) := FreeGroup.invRev hw19
private def hw21 : Word (Fin 2) := hw17 ++ hw20
private def hw22 : Word (Fin 2) := FreeGroup.invRev hw20
private def hw23 : Word (Fin 2) := hw22 ++ hw15
private def hw24 : Word (Fin 2) := hw0 ++ hw22
private def hw25 : Word (Fin 2) := FreeGroup.invRev hw24
private def hw26 : Word (Fin 2) := FreeGroup.invRev hw0
private def hw27 : Word (Fin 2) := hw24 ++ hw0
private def hw28 : Word (Fin 2) := hw27 ++ hw0
private def hw29 : Word (Fin 2) := hw28 ++ hw0
private def hw30 : Word (Fin 2) := hw29 ++ hw24
private def hw31 : Word (Fin 2) := hw30 ++ hw0
private def hw32 : Word (Fin 2) := hw31 ++ hw0
private def hw33 : Word (Fin 2) := hw32 ++ hw0
private def hw34 : Word (Fin 2) := hw33 ++ hw24
private def hw35 : Word (Fin 2) := hw34 ++ hw0
private def hw36 : Word (Fin 2) := hw35 ++ hw0
private def hw37 : Word (Fin 2) := hw36 ++ hw0
private def hw38 : Word (Fin 2) := hw37 ++ hw24
private def hw39 : Word (Fin 2) := hw38 ++ hw0
private def hw40 : Word (Fin 2) := hw39 ++ hw0
private def hw41 : Word (Fin 2) := FreeGroup.invRev hw40
private def hw42 : Word (Fin 2) := hw41 ++ hw0
private def hw43 : Word (Fin 2) := FreeGroup.invRev hw42
private def hw44 : Word (Fin 2) := hw43 ++ hw26
private def hw45 : Word (Fin 2) := FreeGroup.invRev hw26
private def hw46 : Word (Fin 2) := hw45 ++ hw44
private def hw47 : Word (Fin 2) := FreeGroup.invRev hw46
private def hw49 : Word (Fin 2) := hw25 ++ hw43
private def hw50 : Word (Fin 2) := FreeGroup.invRev hw47
private def hw55 : Word (Fin 2) := hw43 ++ hw50
private def hw56 : Word (Fin 2) := FreeGroup.invRev hw55
private def hw57 : Word (Fin 2) := FreeGroup.invRev hw56
private def hw58 : Word (Fin 2) := hw57 ++ hw47
private def hw59 : Word (Fin 2) := hw22 ++ hw49
private def hw64 : Word (Fin 2) := FreeGroup.invRev hw49
private def hw69 : Word (Fin 2) := hw64 ++ hw20
private def hw71 : Word (Fin 2) := hw21 ++ hw42
private def hw72 : Word (Fin 2) := hw71 ++ hw26
private def hw73 : Word (Fin 2) := hw72 ++ hw69
private def hw74 : Word (Fin 2) := hw73 ++ hw23
private def hw75 : Word (Fin 2) := hw74 ++ hw1
private def hw76 : Word (Fin 2) := hw75 ++ hw12
private def hw77 : Word (Fin 2) := hw76 ++ hw59
private def hw78 : Word (Fin 2) := hw77 ++ hw58
private def hw79 : Word (Fin 2) := hw78 ++ hw0
private def hw80 : Word (Fin 2) := hw0 ++ hw79
private def hw81 : Word (Fin 2) := FreeGroup.invRev hw80
private def hw82 : Word (Fin 2) := hw0 ++ hw0
private def hw83 : Word (Fin 2) := hw82 ++ hw0
private def hw84 : Word (Fin 2) := hw83 ++ hw26
private def hw85 : Word (Fin 2) := hw84 ++ hw81
private def hw86 : Word (Fin 2) := hw85 ++ hw0
private def hw87 : Word (Fin 2) := hw86 ++ hw14
private def hw88 : Word (Fin 2) := hw87 ++ hw1
private def hw89 : Word (Fin 2) := hw88 ++ hw42
private def hw90 : Word (Fin 2) := hw89 ++ hw69
private def hw91 : Word (Fin 2) := hw90 ++ hw23
private def hw92 : Word (Fin 2) := hw91 ++ hw81
private def hw93 : Word (Fin 2) := hw92 ++ hw69
private def hw94 : Word (Fin 2) := hw93 ++ hw23
private def hw95 : Word (Fin 2) := hw94 ++ hw14
private def hw96 : Word (Fin 2) := hw95 ++ hw1
private def hw97 : Word (Fin 2) := hw96 ++ hw26
private def hw98 : Word (Fin 2) := FreeGroup.invRev hw97
private def hw99 : Word (Fin 2) := hw98 ++ hw0
private def hw100 : Word (Fin 2) := FreeGroup.invRev hw99
private def hw101 : Word (Fin 2) := hw0 ++ hw2
private def hw102 : Word (Fin 2) := hw101 ++ hw26
private def hw103 : Word (Fin 2) := hw102 ++ hw42
private def hw104 : Word (Fin 2) := hw103 ++ hw26
private def hw105 : Word (Fin 2) := hw104 ++ hw42
private def hw106 : Word (Fin 2) := hw105 ++ hw69
private def hw107 : Word (Fin 2) := hw106 ++ hw23
private def hw108 : Word (Fin 2) := hw107 ++ hw80
private def hw109 : Word (Fin 2) := hw108 ++ hw21
private def hw110 : Word (Fin 2) := hw109 ++ hw59
private def hw111 : Word (Fin 2) := hw110 ++ hw0
private def hw112 : Word (Fin 2) := hw111 ++ hw58
private def hw113 : Word (Fin 2) := hw112 ++ hw0
private def hw114 : Word (Fin 2) := hw113 ++ hw58
private def hw115 : Word (Fin 2) := hw114 ++ hw14
private def hw116 : Word (Fin 2) := hw115 ++ hw1
private def hw117 : Word (Fin 2) := hw116 ++ hw26
private def hw118 : Word (Fin 2) := hw117 ++ hw26
private def hw119 : Word (Fin 2) := hw118 ++ hw100
private def hw120 : Word (Fin 2) := FreeGroup.invRev hw119
private def hw121 : Word (Fin 2) := hw120 ++ hw0
private def hw122 : Word (Fin 2) := hw121 ++ hw100
variable {G : Type*} [Group G] (H : Subgroup G) (g : Fin 2 → G) (h : Fin 2 → H)
variable (seed0 : eval g [(0, true)] = (eval (G := H) h [(0, true)] : G))
variable (seed1 : eval g [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] = (eval (G := H) h [(1, true)] : G))
variable (r0 : eval g [(0, true),(0, true)] = 1)
variable (r1 : eval g [(1, true),(1, true),(1, true)] = 1)
variable (r2 : eval g [(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] = 1)
variable (r3 : eval g [(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true)] = 1)
variable (r4 : eval g [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] = 1)
variable (r5 : eval g [(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] = 1)
include H g h seed0 seed1 r0 r1 r2 r3 r4 r5
private theorem n5 : Witness H g h [(0, true)] [] hw1 := by
  simpa only [hw1] using (FinitePresentationConstructiveCosetLink.subgroup H g h [(0, true)] [(0, true)] seed0)
private theorem n6 : Witness H g h [] [(0, true)] hw2 := by
  simpa only [hw2] using (FinitePresentationConstructiveCosetLink.symm H g h (n5 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n7 : Witness H g h [(0, false)] [(0, true),(0, false)] hw2 := by
  simpa only [hw2, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n6 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n8 : Witness H g h [(0, false)] [] hw2 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n7 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(0, false)] : Word (Fin 2)) = [(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(0, true),(0, false)] : Word (Fin 2)) = [] := by decide +kernel
  simpa only [hu,hv,hw2] using he
private theorem n9 : Witness H g h [(1, false)] [(1, false)] hw0 := by
  simpa only [hw0] using (FinitePresentationConstructiveCosetLink.free H g h [(1, false)] [(1, false)] (by decide))
private theorem n10 : Witness H g h [(1, false),(1, true)] [(1, false),(1, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n9 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n11 : Witness H g h [] [] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n10 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(1, true)] : Word (Fin 2)) = [] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(1, true)] : Word (Fin 2)) = [] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n12 : Witness H g h [(1, false),(0, true)] [(1, false),(0, true)] hw0 := by
  simpa only [hw0] using (FinitePresentationConstructiveCosetLink.free H g h [(1, false),(0, true)] [(1, false),(0, true)] (by decide))
private theorem n15 : Witness H g h [(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true)] hw0 := by
  simpa only [hw0] using (FinitePresentationConstructiveCosetLink.free H g h [(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true)] (by decide))
private theorem n18 : Witness H g h [(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true)] hw0 := by
  simpa only [hw0] using (FinitePresentationConstructiveCosetLink.free H g h [(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true)] (by decide))
private theorem n21 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw0 := by
  simpa only [hw0] using (FinitePresentationConstructiveCosetLink.free H g h [(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide))
private theorem n24 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw0 := by
  simpa only [hw0] using (FinitePresentationConstructiveCosetLink.free H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide))
private theorem n54 : Witness H g h [(0, true),(1, false)] [(1, false)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n5 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n55 : Witness H g h [(0, true),(1, false),(0, true)] [(1, false),(0, true)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n54 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n56 : Witness H g h [(0, true),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n55 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n57 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n56 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n58 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n57 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n59 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n58 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n60 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n59 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n61 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n60 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n62 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n61 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n63 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n62 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n64 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n63 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n65 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n64 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n66 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n65 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n67 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n66 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n68 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] hw1 := by
  simpa only [hw1, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n67 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n69 : Witness H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [] hw3 := by
  simpa only [hw3] using (FinitePresentationConstructiveCosetLink.subgroup H g h [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true)] seed1)
private theorem n70 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] hw2 := by
  simpa only [hw2] using (FinitePresentationConstructiveCosetLink.symm H g h (n68 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n71 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [] hw4 := by
  simpa only [hw4] using (FinitePresentationConstructiveCosetLink.trans H g h (n70 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n69 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n73 : Witness H g h [] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] hw5 := by
  simpa only [hw5] using (FinitePresentationConstructiveCosetLink.symm H g h (n71 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n74 : Witness H g h [(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] hw5 := by
  simpa only [hw5, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n73 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n75 : Witness H g h [(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] hw5 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n74 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false)] : Word (Fin 2)) = [(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw5] using he
private theorem n76 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, false)] hw6 := by
  simpa only [hw6] using (FinitePresentationConstructiveCosetLink.symm H g h (n75 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n80 : Witness H g h [(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] hw8 := by
  simpa only [hw8] using (FinitePresentationConstructiveCosetLink.symm H g h (n76 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n81 : Witness H g h [(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] hw8 := by
  simpa only [hw8, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n80 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n82 : Witness H g h [(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] hw8 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n81 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, false)] : Word (Fin 2)) = [(1, false),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by decide +kernel
  simpa only [hu,hv,hw8] using he
private theorem n88 : Witness H g h [(1, false),(0, true),(0, true)] [(1, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(0, true),(0, true)] [(1, false)] r0)
private theorem n89 : Witness H g h [(1, false),(0, true),(0, true),(0, false)] [(1, false),(0, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n88 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n90 : Witness H g h [(1, false),(0, true)] [(1, false),(0, false)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n89 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, false)] : Word (Fin 2)) = [(1, false),(0, false)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n91 : Witness H g h [(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] hw10 := by
  simpa only [hw10] using (FinitePresentationConstructiveCosetLink.trans H g h (n90 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n82 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n92 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true)] hw11 := by
  simpa only [hw11] using (FinitePresentationConstructiveCosetLink.symm H g h (n91 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n93 : Witness H g h [(1, false),(0, false)] [(1, false),(0, true)] hw12 := by
  simpa only [hw12] using (FinitePresentationConstructiveCosetLink.trans H g h (n82 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n92 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n95 : Witness H g h [(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] hw13 := by
  simpa only [hw13] using (FinitePresentationConstructiveCosetLink.symm H g h (n92 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n96 : Witness H g h [(1, false),(0, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] hw13 := by
  simpa only [hw13, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n95 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n97 : Witness H g h [(1, false),(0, true),(0, true)] [(1, false)] hw14 := by
  simpa only [hw14] using (FinitePresentationConstructiveCosetLink.trans H g h (n96 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n76 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n98 : Witness H g h [(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] hw13 := by
  simpa only [hw13, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n95 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n99 : Witness H g h [(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] hw13 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n98 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw13] using he
private theorem n100 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true)] hw15 := by
  simpa only [hw15] using (FinitePresentationConstructiveCosetLink.symm H g h (n99 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n104 : Witness H g h [(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] hw17 := by
  simpa only [hw17] using (FinitePresentationConstructiveCosetLink.symm H g h (n100 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n108 : Witness H g h [(1, false),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] hw17 := by
  simpa only [hw17, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n104 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n109 : Witness H g h [(1, false),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] hw17 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n108 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw17] using he
private theorem n112 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, false),(0, true),(1, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(0, true),(0, true)] [(1, false),(0, true),(1, true)] r0)
private theorem n113 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] [(1, false),(0, true),(1, true),(0, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n112 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n114 : Witness H g h [(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, false)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n113 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, false)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n115 : Witness H g h [(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] hw19 := by
  simpa only [hw19] using (FinitePresentationConstructiveCosetLink.trans H g h (n114 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n109 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n116 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true)] hw20 := by
  simpa only [hw20] using (FinitePresentationConstructiveCosetLink.symm H g h (n115 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n117 : Witness H g h [(1, false),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, true)] hw21 := by
  simpa only [hw21] using (FinitePresentationConstructiveCosetLink.trans H g h (n109 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n116 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n119 : Witness H g h [(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] hw22 := by
  simpa only [hw22] using (FinitePresentationConstructiveCosetLink.symm H g h (n116 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n120 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] hw22 := by
  simpa only [hw22, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n119 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n121 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] hw22 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n120 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw22] using he
private theorem n122 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] hw22 := by
  simpa only [hw22, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n119 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n123 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, false),(0, true),(1, true)] hw23 := by
  simpa only [hw23] using (FinitePresentationConstructiveCosetLink.trans H g h (n122 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n100 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n127 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(0, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(1, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(0, true)] r1)
private theorem n128 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n127 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n129 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, false)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n128 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, false)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n130 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] hw24 := by
  simpa only [hw24] using (FinitePresentationConstructiveCosetLink.trans H g h (n129 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n121 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n131 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] hw25 := by
  simpa only [hw25] using (FinitePresentationConstructiveCosetLink.symm H g h (n130 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n136 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(0, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] r0)
private theorem n137 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] hw26 := by
  simpa only [hw26] using (FinitePresentationConstructiveCosetLink.symm H g h (n136 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n138 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true),(0, false)] hw26 := by
  simpa only [hw26, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n137 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n139 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw26 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n138 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw26] using he
private theorem n142 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(0, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] r0)
private theorem n143 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] hw26 := by
  simpa only [hw26] using (FinitePresentationConstructiveCosetLink.symm H g h (n142 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n144 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(0, false)] hw26 := by
  simpa only [hw26, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n143 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n145 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] hw26 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n144 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw26] using he
private theorem n148 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(0, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] r0)
private theorem n152 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] hw24 := by
  simpa only [hw24, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n130 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n153 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] hw27 := by
  simpa only [hw27] using (FinitePresentationConstructiveCosetLink.trans H g h (n152 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n148 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n154 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] hw27 := by
  simpa only [hw27, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n153 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n155 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] hw27 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n154 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw27] using he
private theorem n156 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] hw27 := by
  simpa only [hw27, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n155 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n157 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw28 := by
  simpa only [hw28] using (FinitePresentationConstructiveCosetLink.trans H g h (n156 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n142 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n158 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] hw28 := by
  simpa only [hw28, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n157 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n159 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw28 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n158 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw28] using he
private theorem n160 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] hw28 := by
  simpa only [hw28, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n159 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n161 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw29 := by
  simpa only [hw29] using (FinitePresentationConstructiveCosetLink.trans H g h (n160 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n136 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n162 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] hw29 := by
  simpa only [hw29, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n161 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n163 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] hw30 := by
  simpa only [hw30] using (FinitePresentationConstructiveCosetLink.trans H g h (n162 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n130 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n164 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] hw30 := by
  simpa only [hw30, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n163 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n165 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] hw31 := by
  simpa only [hw31] using (FinitePresentationConstructiveCosetLink.trans H g h (n164 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n148 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n166 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] hw31 := by
  simpa only [hw31, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n165 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n167 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] hw31 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n166 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw31] using he
private theorem n168 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] hw31 := by
  simpa only [hw31, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n167 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n169 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw32 := by
  simpa only [hw32] using (FinitePresentationConstructiveCosetLink.trans H g h (n168 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n142 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n170 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] hw32 := by
  simpa only [hw32, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n169 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n171 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw32 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n170 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw32] using he
private theorem n172 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] hw32 := by
  simpa only [hw32, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n171 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n173 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw33 := by
  simpa only [hw33] using (FinitePresentationConstructiveCosetLink.trans H g h (n172 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n136 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n174 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] hw33 := by
  simpa only [hw33, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n173 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n175 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] hw34 := by
  simpa only [hw34] using (FinitePresentationConstructiveCosetLink.trans H g h (n174 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n130 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n176 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] hw34 := by
  simpa only [hw34, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n175 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n177 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] hw35 := by
  simpa only [hw35] using (FinitePresentationConstructiveCosetLink.trans H g h (n176 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n148 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n178 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] hw35 := by
  simpa only [hw35, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n177 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n179 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] hw35 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n178 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw35] using he
private theorem n180 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] hw35 := by
  simpa only [hw35, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n179 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n181 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw36 := by
  simpa only [hw36] using (FinitePresentationConstructiveCosetLink.trans H g h (n180 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n142 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n182 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] hw36 := by
  simpa only [hw36, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n181 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n183 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw36 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n182 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw36] using he
private theorem n184 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] hw36 := by
  simpa only [hw36, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n183 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n185 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw37 := by
  simpa only [hw37] using (FinitePresentationConstructiveCosetLink.trans H g h (n184 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n136 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n186 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] hw37 := by
  simpa only [hw37, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n185 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n187 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] hw38 := by
  simpa only [hw38] using (FinitePresentationConstructiveCosetLink.trans H g h (n186 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n130 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n188 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(0, true)] hw38 := by
  simpa only [hw38, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n187 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n189 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] hw39 := by
  simpa only [hw39] using (FinitePresentationConstructiveCosetLink.trans H g h (n188 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n148 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n190 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] hw39 := by
  simpa only [hw39, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n189 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n191 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] hw39 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n190 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw39] using he
private theorem n192 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] hw39 := by
  simpa only [hw39, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n191 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n193 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw40 := by
  simpa only [hw40] using (FinitePresentationConstructiveCosetLink.trans H g h (n192 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n142 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n194 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] hw41 := by
  simpa only [hw41] using (FinitePresentationConstructiveCosetLink.symm H g h (n193 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n195 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] r2)
private theorem n196 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n195 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n197 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(0, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n196 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n198 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n197 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(0, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n199 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw42 := by
  simpa only [hw42] using (FinitePresentationConstructiveCosetLink.trans H g h (n194 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n198 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n201 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw43 := by
  simpa only [hw43] using (FinitePresentationConstructiveCosetLink.symm H g h (n199 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n202 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] hw43 := by
  simpa only [hw43, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n201 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n203 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] hw44 := by
  simpa only [hw44] using (FinitePresentationConstructiveCosetLink.trans H g h (n202 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n145 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n204 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] hw45 := by
  simpa only [hw45] using (FinitePresentationConstructiveCosetLink.symm H g h (n139 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n205 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] hw46 := by
  simpa only [hw46] using (FinitePresentationConstructiveCosetLink.trans H g h (n204 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n203 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n206 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw47 := by
  simpa only [hw47] using (FinitePresentationConstructiveCosetLink.symm H g h (n205 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n209 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] hw43 := by
  simpa only [hw43, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n201 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n210 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw43 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n209 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw43] using he
private theorem n211 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw49 := by
  simpa only [hw49] using (FinitePresentationConstructiveCosetLink.trans H g h (n131 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n210 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n212 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] hw50 := by
  simpa only [hw50] using (FinitePresentationConstructiveCosetLink.symm H g h (n206 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n221 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] hw50 := by
  simpa only [hw50, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n212 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n222 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] hw55 := by
  simpa only [hw55] using (FinitePresentationConstructiveCosetLink.trans H g h (n201 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n221 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n223 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw56 := by
  simpa only [hw56] using (FinitePresentationConstructiveCosetLink.symm H g h (n222 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n224 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] hw57 := by
  simpa only [hw57] using (FinitePresentationConstructiveCosetLink.symm H g h (n223 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n225 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] hw57 := by
  simpa only [hw57, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n224 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n226 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] hw57 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n225 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw57] using he
private theorem n227 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw58 := by
  simpa only [hw58] using (FinitePresentationConstructiveCosetLink.trans H g h (n226 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n206 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n228 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw59 := by
  simpa only [hw59] using (FinitePresentationConstructiveCosetLink.trans H g h (n121 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n211 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n235 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] hw64 := by
  simpa only [hw64] using (FinitePresentationConstructiveCosetLink.symm H g h (n211 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n244 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] hw64 := by
  simpa only [hw64, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n235 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n245 : Witness H g h [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true)] hw69 := by
  simpa only [hw69] using (FinitePresentationConstructiveCosetLink.trans H g h (n244 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n116 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n247 : Witness H g h [(1, true)] [(1, true)] hw0 := by
  simpa only [hw0] using (FinitePresentationConstructiveCosetLink.free H g h [(1, true)] [(1, true)] (by decide))
private theorem n252 : Witness H g h [(1, true),(1, true),(1, true)] [] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(1, true),(1, true),(1, true)] [] r1)
private theorem n253 : Witness H g h [(1, true),(1, true),(1, true),(1, false)] [(1, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n252 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n254 : Witness H g h [(1, true),(1, true)] [(1, false)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n253 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(1, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false)] : Word (Fin 2)) = [(1, false)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n258 : Witness H g h [(1, false),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(1, true)] hw0 := by
  simpa only [hw0] using (FinitePresentationConstructiveCosetLink.free H g h [(1, false),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(1, true)] (by decide))
private theorem n263 : Witness H g h [(1, false),(0, true),(1, true),(1, true),(1, true),(1, true)] [(1, false),(0, true),(1, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(1, true),(1, true),(1, true)] [(1, false),(0, true),(1, true)] r1)
private theorem n264 : Witness H g h [(1, false),(0, true),(1, true),(1, true),(1, true),(1, true),(1, false)] [(1, false),(0, true),(1, true),(1, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n263 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n265 : Witness H g h [(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, false),(0, true)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n264 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, true),(1, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(1, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n266 : Witness H g h [(1, false),(0, true)] [(1, false),(0, true),(1, true),(1, true),(1, true)] hw26 := by
  simpa only [hw26] using (FinitePresentationConstructiveCosetLink.symm H g h (n265 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n267 : Witness H g h [(1, false),(0, true),(1, false)] [(1, false),(0, true),(1, true),(1, true),(1, true),(1, false)] hw26 := by
  simpa only [hw26, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n266 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n268 : Witness H g h [(1, false),(0, true),(1, false)] [(1, false),(0, true),(1, true),(1, true)] hw26 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n267 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw26] using he
private theorem n269 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw21 := by
  simpa only [hw21, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n117 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n270 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw21 := by
  simpa only [hw21, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n269 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n271 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw21 := by
  simpa only [hw21, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n270 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n272 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw71 := by
  simpa only [hw71] using (FinitePresentationConstructiveCosetLink.trans H g h (n271 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n199 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n273 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] hw71 := by
  simpa only [hw71, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n272 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n274 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw72 := by
  simpa only [hw72] using (FinitePresentationConstructiveCosetLink.trans H g h (n273 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n139 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n275 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] hw72 := by
  simpa only [hw72, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n274 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n276 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] [(1, false),(0, true),(1, true),(0, true)] hw73 := by
  simpa only [hw73] using (FinitePresentationConstructiveCosetLink.trans H g h (n275 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n245 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n277 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(0, true)] hw73 := by
  simpa only [hw73, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n276 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n278 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true)] [(1, false),(0, true),(1, true)] hw74 := by
  simpa only [hw74] using (FinitePresentationConstructiveCosetLink.trans H g h (n277 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n123 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n279 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(1, false)] hw74 := by
  simpa only [hw74, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n278 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n280 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false)] [(1, false),(0, true)] hw74 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n279 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw74] using he
private theorem n281 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] [(1, false),(0, true),(0, false)] hw74 := by
  simpa only [hw74, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n280 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n282 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] [(1, false)] hw74 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n281 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(0, false)] : Word (Fin 2)) = [(1, false)] := by decide +kernel
  simpa only [hu,hv,hw74] using he
private theorem n283 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] [(1, false),(1, true)] hw74 := by
  simpa only [hw74, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n282 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n284 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] [] hw74 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n283 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(1, true)] : Word (Fin 2)) = [] := by decide +kernel
  simpa only [hu,hv,hw74] using he
private theorem n285 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true)] [(0, true)] hw74 := by
  simpa only [hw74, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n284 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n286 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true)] [] hw75 := by
  simpa only [hw75] using (FinitePresentationConstructiveCosetLink.trans H g h (n285 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n5 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n287 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false)] [(1, false)] hw75 := by
  simpa only [hw75, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n286 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n288 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] [(1, false),(0, false)] hw75 := by
  simpa only [hw75, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n287 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n289 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] [(1, false),(0, true)] hw76 := by
  simpa only [hw76] using (FinitePresentationConstructiveCosetLink.trans H g h (n288 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n93 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n290 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] [(1, false),(0, true),(1, true)] hw76 := by
  simpa only [hw76, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n289 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n291 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true)] hw76 := by
  simpa only [hw76, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n290 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n292 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, false)] hw76 := by
  simpa only [hw76, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n291 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n293 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw77 := by
  simpa only [hw77] using (FinitePresentationConstructiveCosetLink.trans H g h (n292 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n228 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n294 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] hw77 := by
  simpa only [hw77, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n293 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n295 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw77 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n294 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw77] using he
private theorem n296 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] hw77 := by
  simpa only [hw77, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n295 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n297 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw78 := by
  simpa only [hw78] using (FinitePresentationConstructiveCosetLink.trans H g h (n296 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n227 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n298 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] hw78 := by
  simpa only [hw78, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n297 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n299 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw79 := by
  simpa only [hw79] using (FinitePresentationConstructiveCosetLink.trans H g h (n298 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n136 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n300 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] hw79 := by
  simpa only [hw79, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n299 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n301 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true)] hw79 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n300 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw79] using he
private theorem n302 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(0, false)] hw79 := by
  simpa only [hw79, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n301 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n303 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] [(1, false),(0, true),(1, true)] hw79 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n302 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw79] using he
private theorem n304 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] [(1, false),(0, true),(1, true),(1, true)] hw79 := by
  simpa only [hw79, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n303 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n306 : Witness H g h [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true)] r3)
private theorem n307 : Witness H g h [(1, false),(0, true),(1, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n306 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false),(1, true),(0, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n308 : Witness H g h [(1, false),(0, true),(1, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(0, false),(1, false),(0, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n307 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false),(1, false),(0, true)])
private theorem n309 : Witness H g h [(1, false),(0, true),(1, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true)] [(1, false),(0, true),(1, true)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n308 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(0, false),(1, false),(0, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n310 : Witness H g h [(1, false),(0, true),(1, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n309 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)])
private theorem n311 : Witness H g h [(1, false),(0, true),(1, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n310 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(1, true),(0, false),(1, false),(0, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(1, true),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true),(0, true),(1, false),(0, false),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n312 : Witness H g h [(1, false),(0, true),(1, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(1, true)] hw80 := by
  simpa only [hw80] using (FinitePresentationConstructiveCosetLink.trans H g h (n311 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n304 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n313 : Witness H g h [(1, false),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(1, true),(0, false)] hw81 := by
  simpa only [hw81] using (FinitePresentationConstructiveCosetLink.symm H g h (n312 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n314 : Witness H g h [(1, false),(0, true),(1, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(1, true),(0, false),(0, true)] hw81 := by
  simpa only [hw81, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n313 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n315 : Witness H g h [(1, false),(0, true),(1, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(1, true)] hw81 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n314 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, true),(0, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(1, true),(0, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, true),(0, false),(0, true)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw81] using he
private theorem n316 : Witness H g h [(1, true),(0, true)] [(1, true),(0, true)] hw0 := by
  simpa only [hw0] using (FinitePresentationConstructiveCosetLink.free H g h [(1, true),(0, true)] [(1, true),(0, true)] (by decide))
private theorem n321 : Witness H g h [(1, true),(0, true),(0, true)] [(1, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(0, true),(0, true)] [(1, true)] r0)
private theorem n322 : Witness H g h [(1, true)] [(1, true),(0, true),(0, true)] hw26 := by
  simpa only [hw26] using (FinitePresentationConstructiveCosetLink.symm H g h (n321 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n323 : Witness H g h [(1, true),(0, false)] [(1, true),(0, true),(0, true),(0, false)] hw26 := by
  simpa only [hw26, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n322 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n324 : Witness H g h [(1, true),(0, false)] [(1, true),(0, true)] hw26 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n323 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, false)] : Word (Fin 2)) = [(1, true),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw26] using he
private theorem n325 : Witness H g h [(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true)] hw0 := by
  simpa only [hw0] using (FinitePresentationConstructiveCosetLink.free H g h [(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true)] (by decide))
private theorem n328 : Witness H g h [(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(1, true)] hw0 := by
  simpa only [hw0] using (FinitePresentationConstructiveCosetLink.free H g h [(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(1, true)] (by decide))
private theorem n333 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true)] r1)
private theorem n334 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(1, true),(1, false)] [(1, true),(0, true),(1, true),(1, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n333 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n335 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n334 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n336 : Witness H g h [(1, true),(0, true)] [(1, true),(0, true),(1, true),(1, true),(1, true)] hw26 := by
  simpa only [hw26] using (FinitePresentationConstructiveCosetLink.symm H g h (n335 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n337 : Witness H g h [(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(1, true),(1, true),(1, false)] hw26 := by
  simpa only [hw26, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n336 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n338 : Witness H g h [(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(1, true)] hw26 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n337 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw26] using he
private theorem n339 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(0, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n335 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n340 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true)] [(1, true)] hw82 := by
  simpa only [hw82] using (FinitePresentationConstructiveCosetLink.trans H g h (n339 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n321 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n341 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true)] [(1, true),(1, true)] hw82 := by
  simpa only [hw82, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n340 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n342 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true)] [(1, false)] hw83 := by
  simpa only [hw83] using (FinitePresentationConstructiveCosetLink.trans H g h (n341 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n254 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n343 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true)] hw83 := by
  simpa only [hw83, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n342 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n344 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, false)] hw83 := by
  simpa only [hw83, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n343 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n345 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(1, true)] hw84 := by
  simpa only [hw84] using (FinitePresentationConstructiveCosetLink.trans H g h (n344 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n268 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n346 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, false),(0, true),(1, true),(1, true),(0, true)] hw84 := by
  simpa only [hw84, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n345 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n347 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, false),(0, true),(1, true),(1, true)] hw85 := by
  simpa only [hw85] using (FinitePresentationConstructiveCosetLink.trans H g h (n346 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n315 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n348 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(1, true),(1, true)] hw85 := by
  simpa only [hw85, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n347 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n349 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, false),(0, true)] hw86 := by
  simpa only [hw86] using (FinitePresentationConstructiveCosetLink.trans H g h (n348 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n265 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n350 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(0, true)] hw86 := by
  simpa only [hw86, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n349 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n351 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, false)] hw87 := by
  simpa only [hw87] using (FinitePresentationConstructiveCosetLink.trans H g h (n350 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n97 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n352 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(1, true)] hw87 := by
  simpa only [hw87, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n351 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n353 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [] hw87 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n352 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(1, true)] : Word (Fin 2)) = [] := by decide +kernel
  simpa only [hu,hv,hw87] using he
private theorem n354 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(0, true)] hw87 := by
  simpa only [hw87, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n353 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n355 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [] hw88 := by
  simpa only [hw88] using (FinitePresentationConstructiveCosetLink.trans H g h (n354 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n5 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n356 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false)] hw88 := by
  simpa only [hw88, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n355 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n357 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, false),(0, true)] hw88 := by
  simpa only [hw88, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n356 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n358 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true)] hw88 := by
  simpa only [hw88, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n357 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n359 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true)] hw88 := by
  simpa only [hw88, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n358 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n360 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw88 := by
  simpa only [hw88, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n359 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n361 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw88 := by
  simpa only [hw88, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n360 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n362 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw88 := by
  simpa only [hw88, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n361 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n363 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw89 := by
  simpa only [hw89] using (FinitePresentationConstructiveCosetLink.trans H g h (n362 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n199 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n364 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw89 := by
  simpa only [hw89, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n363 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n365 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] hw89 := by
  simpa only [hw89, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n364 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n366 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true)] hw90 := by
  simpa only [hw90] using (FinitePresentationConstructiveCosetLink.trans H g h (n365 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n245 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n367 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(0, true)] hw90 := by
  simpa only [hw90, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n366 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n368 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true)] hw91 := by
  simpa only [hw91] using (FinitePresentationConstructiveCosetLink.trans H g h (n367 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n123 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n369 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(1, true)] hw91 := by
  simpa only [hw91, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n368 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n370 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(1, true),(0, true)] hw91 := by
  simpa only [hw91, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n369 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n371 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(1, true)] hw92 := by
  simpa only [hw92] using (FinitePresentationConstructiveCosetLink.trans H g h (n370 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n315 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n372 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(1, true),(1, false)] hw92 := by
  simpa only [hw92, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n371 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n373 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true)] hw92 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n372 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw92] using he
private theorem n374 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true)] hw92 := by
  simpa only [hw92, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n373 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n375 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw92 := by
  simpa only [hw92, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n374 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n376 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw92 := by
  simpa only [hw92, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n375 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n377 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] hw92 := by
  simpa only [hw92, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n376 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n378 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true)] hw93 := by
  simpa only [hw93] using (FinitePresentationConstructiveCosetLink.trans H g h (n377 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n245 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n379 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(0, true)] hw93 := by
  simpa only [hw93, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n378 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n380 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true)] hw94 := by
  simpa only [hw94] using (FinitePresentationConstructiveCosetLink.trans H g h (n379 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n123 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n381 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true),(1, true),(1, false)] hw94 := by
  simpa only [hw94, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n380 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n382 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, false),(0, true)] hw94 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n381 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw94] using he
private theorem n383 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, false),(0, true),(0, true)] hw94 := by
  simpa only [hw94, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n382 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n384 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, false)] hw95 := by
  simpa only [hw95] using (FinitePresentationConstructiveCosetLink.trans H g h (n383 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n97 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n385 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, false),(1, true)] hw95 := by
  simpa only [hw95, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n384 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n386 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [] hw95 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n385 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(1, true)] : Word (Fin 2)) = [] := by decide +kernel
  simpa only [hu,hv,hw95] using he
private theorem n387 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(0, true)] hw95 := by
  simpa only [hw95, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n386 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n388 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [] hw96 := by
  simpa only [hw96] using (FinitePresentationConstructiveCosetLink.trans H g h (n387 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n5 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n389 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true)] hw96 := by
  simpa only [hw96, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n388 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n390 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true)] hw96 := by
  simpa only [hw96, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n389 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n391 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, false)] hw96 := by
  simpa only [hw96, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n390 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n392 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(1, true)] hw97 := by
  simpa only [hw97] using (FinitePresentationConstructiveCosetLink.trans H g h (n391 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n338 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n393 : Witness H g h [(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw98 := by
  simpa only [hw98] using (FinitePresentationConstructiveCosetLink.symm H g h (n392 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n394 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] hw98 := by
  simpa only [hw98, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n393 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n395 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(1, true),(0, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(1, true),(0, false)] r4)
private theorem n396 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(1, true),(0, false)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n395 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(0, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(0, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(0, false)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n397 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(1, true),(0, false),(0, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n396 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n398 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(1, true)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n397 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(0, false),(0, true)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n399 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(1, true)] hw99 := by
  simpa only [hw99] using (FinitePresentationConstructiveCosetLink.trans H g h (n394 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n398 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n400 : Witness H g h [(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(1, true),(0, true)] hw100 := by
  simpa only [hw100] using (FinitePresentationConstructiveCosetLink.symm H g h (n399 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n401 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(1, true),(0, true),(0, false)] hw100 := by
  simpa only [hw100, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n400 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n402 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(1, true),(1, true)] hw100 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n401 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(0, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw100] using he
private theorem n403 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false)] [(1, true),(0, true),(0, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n335 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n404 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false)] [(1, true)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n403 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, true)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n405 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false)] [(1, true),(1, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n404 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n406 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false)] [] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n405 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(1, false)] : Word (Fin 2)) = [] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n407 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false)] [(0, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n406 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n408 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false)] [] hw101 := by
  simpa only [hw101] using (FinitePresentationConstructiveCosetLink.trans H g h (n407 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n8 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n409 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, false)] hw101 := by
  simpa only [hw101, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n408 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n410 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true)] [(1, false),(0, true)] hw101 := by
  simpa only [hw101, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n409 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n411 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true)] hw101 := by
  simpa only [hw101, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n410 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n412 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true)] hw101 := by
  simpa only [hw101, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n411 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n413 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw101 := by
  simpa only [hw101, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n412 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n414 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] hw101 := by
  simpa only [hw101, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n413 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n415 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw102 := by
  simpa only [hw102] using (FinitePresentationConstructiveCosetLink.trans H g h (n414 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n139 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n416 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw102 := by
  simpa only [hw102, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n415 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n417 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw103 := by
  simpa only [hw103] using (FinitePresentationConstructiveCosetLink.trans H g h (n416 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n199 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n418 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] hw103 := by
  simpa only [hw103, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n417 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n419 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw104 := by
  simpa only [hw104] using (FinitePresentationConstructiveCosetLink.trans H g h (n418 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n139 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n420 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] hw104 := by
  simpa only [hw104, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n419 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n421 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw105 := by
  simpa only [hw105] using (FinitePresentationConstructiveCosetLink.trans H g h (n420 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n199 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n422 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw105 := by
  simpa only [hw105, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n421 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n423 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] hw105 := by
  simpa only [hw105, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n422 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n424 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true)] hw106 := by
  simpa only [hw106] using (FinitePresentationConstructiveCosetLink.trans H g h (n423 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n245 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n425 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(0, true)] hw106 := by
  simpa only [hw106, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n424 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n426 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true)] hw107 := by
  simpa only [hw107] using (FinitePresentationConstructiveCosetLink.trans H g h (n425 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n123 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n427 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(1, true)] hw107 := by
  simpa only [hw107, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n426 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n428 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(1, true),(0, false)] hw107 := by
  simpa only [hw107, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n427 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n429 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(1, true)] hw108 := by
  simpa only [hw108] using (FinitePresentationConstructiveCosetLink.trans H g h (n428 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n312 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n430 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] [(1, false),(0, true),(1, true),(1, true),(1, false)] hw108 := by
  simpa only [hw108, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n429 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n431 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] [(1, false),(0, true),(1, true)] hw108 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n430 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw108] using he
private theorem n432 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, false)] hw108 := by
  simpa only [hw108, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n431 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n433 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true)] hw109 := by
  simpa only [hw109] using (FinitePresentationConstructiveCosetLink.trans H g h (n432 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n117 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n434 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, false)] hw109 := by
  simpa only [hw109, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n433 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n435 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw110 := by
  simpa only [hw110] using (FinitePresentationConstructiveCosetLink.trans H g h (n434 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n228 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n436 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] hw110 := by
  simpa only [hw110, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n435 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n437 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw111 := by
  simpa only [hw111] using (FinitePresentationConstructiveCosetLink.trans H g h (n436 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n136 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n438 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] hw111 := by
  simpa only [hw111, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n437 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n439 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw112 := by
  simpa only [hw112] using (FinitePresentationConstructiveCosetLink.trans H g h (n438 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n227 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n440 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] hw112 := by
  simpa only [hw112, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n439 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n441 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw113 := by
  simpa only [hw113] using (FinitePresentationConstructiveCosetLink.trans H g h (n440 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n136 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n442 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] hw113 := by
  simpa only [hw113, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n441 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n443 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] hw114 := by
  simpa only [hw114] using (FinitePresentationConstructiveCosetLink.trans H g h (n442 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n227 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n444 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] hw114 := by
  simpa only [hw114, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n443 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n445 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, false),(0, true),(1, true),(0, true),(1, true)] hw114 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n444 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw114] using he
private theorem n446 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] [(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] hw114 := by
  simpa only [hw114, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n445 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n447 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] [(1, false),(0, true),(1, true),(0, true)] hw114 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n446 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw114] using he
private theorem n448 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false)] [(1, false),(0, true),(1, true),(0, true),(0, false)] hw114 := by
  simpa only [hw114, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n447 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n449 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false)] [(1, false),(0, true),(1, true)] hw114 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n448 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(0, true),(0, false)] : Word (Fin 2)) = [(1, false),(0, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw114] using he
private theorem n450 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, false),(0, true),(1, true),(1, false)] hw114 := by
  simpa only [hw114, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n449 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n451 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, false),(0, true)] hw114 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n450 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(0, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, false),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw114] using he
private theorem n452 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true)] [(1, false),(0, true),(0, true)] hw114 := by
  simpa only [hw114, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n451 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n453 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true)] [(1, false)] hw115 := by
  simpa only [hw115] using (FinitePresentationConstructiveCosetLink.trans H g h (n452 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n97 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n454 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true)] [(1, false),(1, true)] hw115 := by
  simpa only [hw115, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n453 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n455 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true)] [] hw115 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n454 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, false),(1, true)] : Word (Fin 2)) = [] := by decide +kernel
  simpa only [hu,hv,hw115] using he
private theorem n456 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] [(0, true)] hw115 := by
  simpa only [hw115, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n455 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n457 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] [] hw116 := by
  simpa only [hw116] using (FinitePresentationConstructiveCosetLink.trans H g h (n456 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n5 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n458 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true)] hw116 := by
  simpa only [hw116, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n457 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, true)])
private theorem n459 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, false)] hw116 := by
  simpa only [hw116, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n458 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n460 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false)] [(1, true),(0, true)] hw117 := by
  simpa only [hw117] using (FinitePresentationConstructiveCosetLink.trans H g h (n459 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n324 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n461 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] [(1, true),(0, true),(1, false)] hw117 := by
  simpa only [hw117, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n460 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n462 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false)] [(1, true),(0, true),(1, true),(1, true)] hw118 := by
  simpa only [hw118] using (FinitePresentationConstructiveCosetLink.trans H g h (n461 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n338 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n463 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(1, true),(0, false)] hw118 := by
  simpa only [hw118, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n462 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false)])
private theorem n464 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(1, true)] hw119 := by
  simpa only [hw119] using (FinitePresentationConstructiveCosetLink.trans H g h (n463 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n402 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n465 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, true),(1, true),(1, false)] hw119 := by
  simpa only [hw119, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n464 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n466 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, true),(0, true),(1, true)] hw119 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n465 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw119] using he
private theorem n468 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false)] [(1, true),(0, true),(1, true),(1, true),(1, false)] hw100 := by
  simpa only [hw100, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n402 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(1, false)])
private theorem n469 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false)] [(1, true),(0, true),(1, true)] hw100 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n468 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(0, false),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw100] using he
private theorem n470 : Witness H g h [(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false)] hw120 := by
  simpa only [hw120] using (FinitePresentationConstructiveCosetLink.symm H g h (n466 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n471 : Witness H g h [(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true)] hw120 := by
  simpa only [hw120, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n470 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, true)])
private theorem n472 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, true),(0, true),(1, true),(0, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, true),(0, true),(1, true),(0, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.relator H g h [(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, true),(0, true),(1, true),(0, true)] r5)
private theorem n473 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, true),(0, true),(1, true),(0, true)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n472 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, true),(0, true),(1, true),(0, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, true),(0, true),(1, true),(0, true)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, true),(0, true),(1, true),(0, true)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n474 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, true),(0, true),(1, true),(0, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n473 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)])
private theorem n475 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(1, true)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n474 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, true),(0, true),(1, true),(0, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n476 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(0, false),(1, false)] [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false)] hw0 := by
  simpa only [hw0, List.nil_append, List.cons_append] using (FinitePresentationConstructiveCosetLink.right H g h (n475 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) [(0, false),(1, false)])
private theorem n477 : Witness H g h [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false)] hw0 := by
  have he := (FinitePresentationConstructiveCosetLink.reduce_endpoints H g h (n476 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
  have hu : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(0, false),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true),(1, true),(0, true),(1, true),(0, false),(1, false),(0, false),(1, false),(0, true)] := by decide +kernel
  have hv : FreeGroup.reduce ([(1, true),(0, true),(1, true),(1, true),(0, false),(1, false)] : Word (Fin 2)) = [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false)] := by decide +kernel
  simpa only [hu,hv,hw0] using he
private theorem n478 : Witness H g h [(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(1, true),(0, false),(1, false)] hw121 := by
  simpa only [hw121] using (FinitePresentationConstructiveCosetLink.trans H g h (n471 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n477 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
private theorem n479 : Witness H g h [(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true)] hw122 := by
  simpa only [hw122] using (FinitePresentationConstructiveCosetLink.trans H g h (n478 H g h seed0 seed1 r0 r1 r2 r3 r4 r5) (n469 H g h seed0 seed1 r0 r1 r2 r3 r4 r5))
theorem selected0 : Link H g [(0, true)] [] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n5 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected1 : Link H g [(1, true)] [(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n247 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected2 : Link H g [(1, false),(0, true)] [(1, false),(0, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n12 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected3 : Link H g [] [] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n11 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected4 : Link H g [(1, false),(0, true),(0, true)] [(1, false)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n97 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected5 : Link H g [(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n15 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected6 : Link H g [(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n18 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected7 : Link H g [(1, false),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n258 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected8 : Link H g [(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, false),(0, true),(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n123 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected9 : Link H g [(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n21 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected10 : Link H g [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n24 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected11 : Link H g [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n227 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected12 : Link H g [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n136 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected13 : Link H g [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n245 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected14 : Link H g [(1, true),(0, true)] [(1, true),(0, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n316 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected15 : Link H g [(1, true),(1, true)] [(1, false)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n254 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected16 : Link H g [(1, false),(0, true),(1, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n315 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected17 : Link H g [(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, false),(0, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n265 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected18 : Link H g [(1, true),(0, true),(0, true)] [(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n321 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected19 : Link H g [(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n325 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected20 : Link H g [(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n479 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected21 : Link H g [(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n328 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected22 : Link H g [(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(1, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n399 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
theorem selected23 : Link H g [(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true)] :=
  FinitePresentationConstructiveCosetLink.toLink H g h (n335 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
def reps : Fin 12 → Word (Fin 2) := ![[], [(1, false)], [(1, false),(0, true)], [(1, false),(0, true),(1, true)], [(1, false),(0, true),(1, true),(0, true)], [(1, false),(0, true),(1, true),(0, true),(1, true)], [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)], [(1, true)], [(1, false),(0, true),(1, true),(1, true)], [(1, true),(0, true)], [(1, true),(0, true),(1, true)], [(1, true),(0, true),(1, true),(1, true)]]
private def next1 : Equiv.Perm (Fin 12) where
  toFun := ![0, 2, 1, 4, 3, 6, 5, 9, 8, 7, 10, 11]
  invFun := ![0, 2, 1, 4, 3, 6, 5, 9, 8, 7, 10, 11]
  left_inv := by decide
  right_inv := by decide
private def next2 : Equiv.Perm (Fin 12) where
  toFun := ![7, 0, 3, 8, 5, 6, 4, 1, 2, 10, 11, 9]
  invFun := ![1, 7, 8, 2, 6, 4, 5, 0, 3, 11, 9, 10]
  left_inv := by decide
  right_inv := by decide
def positive : FinitePresentationPositiveCosetCover.PositiveCertificate H g reps where
  initial := ⟨0, by exact FinitePresentationCosetLink.free H g [] [] (by decide)⟩
  next := ![next1,next2]
  positive := by
    intro i a
    fin_cases i <;> fin_cases a
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(0, true)] [(0, true)] (by decide)) (selected0 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, true)] [(1, true)] (by decide)) (selected1 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true)] [(1, false),(0, true)] (by decide)) (selected2 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(1, true)] [] (by decide)) (selected3 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(0, true)] [(1, false),(0, true),(0, true)] (by decide)) (selected4 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(1, true)] [(1, false),(0, true),(1, true)] (by decide)) (selected5 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true)] (by decide)) (selected6 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(1, true)] (by decide)) (selected7 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(0, true)] (by decide)) (selected8 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true)] (by decide)) (selected9 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] (by decide)) (selected10 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] (by decide)) (selected11 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(0, true)] (by decide)) (selected12 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] (by decide)) (selected13 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, true),(0, true)] [(1, true),(0, true)] (by decide)) (selected14 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, true),(1, true)] [(1, true),(1, true)] (by decide)) (selected15 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(1, true),(1, true),(0, true)] [(1, false),(0, true),(1, true),(1, true),(0, true)] (by decide)) (selected16 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, false),(0, true),(1, true),(1, true),(1, true)] (by decide)) (selected17 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, true),(0, true),(0, true)] [(1, true),(0, true),(0, true)] (by decide)) (selected18 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true)] (by decide)) (selected19 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true)] (by decide)) (selected20 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, true),(0, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(1, true)] (by decide)) (selected21 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, true),(0, true),(1, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(1, true),(0, true)] (by decide)) (selected22 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
    · exact FinitePresentationCosetLink.trans (H := H) (g := g) (FinitePresentationCosetLink.free H g [(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, true),(1, true),(1, true)] (by decide)) (selected23 H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
def complete := FinitePresentationPositiveCosetCover.toCertificate H g reps (positive H g h seed0 seed1 r0 r1 r2 r3 r4 r5)
end SymmetricSubgroupAsymptotics.M12Relative12SelectedReplay
