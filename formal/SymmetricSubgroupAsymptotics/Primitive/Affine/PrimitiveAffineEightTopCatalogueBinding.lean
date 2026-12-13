import SymmetricSubgroupAsymptotics.GroupTheory.FiniteGeneratorEquivWordCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameRowTopCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameTop8To9TopCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameTop10To16TopCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.Frames.PrimitiveAffineEightFrameTop17TopCertificate
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightAffineLiteralTops
import SymmetricSubgroupAsymptotics.Primitive.Affine.DegreeTwo.PrimitiveAffineDegreeTwoPairedEightNaturalTops
section

/-!
Exact selected binding of the retained top1/frame0 to the displayed
generators of TransGrp 3.6.5 entry TransitiveGroup(8,13).

The external selected pilot supplies only finite point arrays and words.
Every word and inverse identity below is checked by kernel reduction on
Fin 8. The final theorem proves equality under the displayed ambient
point conjugator. It asserts neither catalogue exhaustiveness nor any
frame or normal-subgroup bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise

namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop1CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  invFun x := (#[7,2,1,4,3,6,5,0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  invFun x := (#[2,7,0,5,6,3,4,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  invFun x := (#[4,5,6,7,0,1,2,3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[1,2,0,5,3,4,6,7] : Array (Fin 8))[x.val]!
  invFun x := (#[2,0,1,4,5,3,6,7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 4) : Equiv.Perm (Fin 8) :=
  if j.val < 2 then
    if j.val < 1 then catalogueGenerator0 else catalogueGenerator1
  else if j.val < 3 then catalogueGenerator2 else catalogueGenerator3

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0,7,1,2,5,6,4,3] : Array (Fin 8))[x.val]!
  invFun x := (#[0,2,3,7,6,4,5,1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 4) : FiniteGeneratorWord (Fin 4) :=
  if j.val < 2 then
    if j.val < 1 then .mul (.generator 3) (.generator 1) else .generator 1
  else if j.val < 3 then .generator 0
  else .mul (.generator 0) (.mul (.generator 1) (.generator 2))

private def backwardWord (j : Fin 4) : FiniteGeneratorWord (Fin 4) :=
  if j.val < 2 then
    if j.val < 1 then .generator 2 else .generator 1
  else if j.val < 3 then .mul (.generator 1) (.mul (.generator 2) (.generator 3))
  else .mul (.generator 0) (.generator 1)

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow0TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

/-- The exact original retained action is conjugate to the displayed
catalogue action, with both directions certified by literal words. -/
theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure
        (Set.range PrimitiveAffineEightFrameRow0TopCertificate.generators) =
      catalogueAction :=
  certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop1CatalogueBinding

end

end

section

/-! Selected retained top2 / TransGrp 3.6.5 entry (8,14).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop2CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 3, 5, 6, 4, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 3, 6, 4, 5, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[3, 5, 6, 0, 7, 1, 2, 4] : Array (Fin 8))[x.val]!
  invFun x := (#[3, 5, 6, 0, 7, 1, 2, 4] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else catalogueGenerator2

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 7, 1, 2, 3, 4, 5, 6] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 3, 4, 5, 6, 7, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 4) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.generator 1) (.generator 0) else if j.val = 1 then .generator 0 else if j.val = 2 then .mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)) else .generator 2

private def backwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 4) :=
  if j.val = 0 then .generator 1 else if j.val = 1 then .mul (.generator 0) (.generator 1) else .generator 3

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow1TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow1TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop2CatalogueBinding
end

end

section

/-! Selected retained top3 / TransGrp 3.6.5 entry (8,33).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop3CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 5, 3, 4, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 4, 5, 3, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 1, 2, 5, 6, 3, 4, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 1, 2, 5, 6, 3, 4, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 5) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else if j.val = 2 then catalogueGenerator2 else if j.val = 3 then catalogueGenerator3 else catalogueGenerator4

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 7, 1, 2, 6, 5, 3, 4] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 3, 6, 7, 5, 4, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 6) : FiniteGeneratorWord (Fin 5) :=
  if j.val = 0 then .mul (.generator 3) (.mul (.generator 1) (.generator 4)) else if j.val = 1 then .generator 4 else if j.val = 2 then .mul (.inv (.generator 3)) (.mul (.generator 4) (.generator 3)) else if j.val = 3 then .mul (.generator 1) (.generator 4) else if j.val = 4 then .mul (.generator 0) (.mul (.inv (.generator 3)) (.mul (.generator 4) (.generator 3))) else .mul (.generator 1) (.generator 2)

private def backwardWord (j : Fin 5) : FiniteGeneratorWord (Fin 6) :=
  if j.val = 0 then .mul (.generator 2) (.generator 4) else if j.val = 1 then .mul (.generator 1) (.generator 3) else if j.val = 2 then .mul (.generator 1) (.mul (.generator 3) (.generator 5)) else if j.val = 3 then .mul (.generator 0) (.generator 3) else .generator 1

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow2TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow2TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop3CatalogueBinding
end

end

section

/-! Selected retained top4 / TransGrp 3.6.5 entry (8,34).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop4CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 2, 1, 3, 4, 5, 6, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 2, 1, 3, 4, 5, 6, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 3, 5, 6, 4, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 3, 6, 4, 5, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 6, 5, 7, 0, 2, 1, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 6, 5, 7, 0, 2, 1, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else catalogueGenerator2

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 1, 2, 7, 3, 4, 5, 6] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 1, 2, 4, 5, 6, 7, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 6) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.generator 0) (.mul (.generator 1) (.generator 0)) else if j.val = 1 then .mul (.generator 1) (.mul (.generator 2) (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))) else if j.val = 2 then .mul (.generator 2) (.mul (.generator 0) (.generator 2)) else if j.val = 3 then .generator 0 else if j.val = 4 then .mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)) else .mul (.generator 0) (.mul (.generator 2) (.mul (.generator 1) (.generator 0)))

private def backwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 6) :=
  if j.val = 0 then .generator 3 else if j.val = 1 then .mul (.generator 4) (.generator 0) else .mul (.generator 0) (.mul (.generator 4) (.mul (.generator 5) (.generator 3)))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow3TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow3TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop4CatalogueBinding
end

end

section

/-! Selected retained top5 / TransGrp 3.6.5 entry (8,42).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop5CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 3, 4, 5, 6, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 3, 4, 5, 6, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else catalogueGenerator2

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 7, 1, 2, 4, 6, 3, 5] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 3, 6, 4, 7, 5, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 7) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.generator 2) (.mul (.generator 1) (.mul (.generator 0) (.generator 2))) else if j.val = 1 then .mul (.generator 2) (.mul (.generator 1) (.mul (.generator 0) (.mul (.inv (.generator 1)) (.generator 2)))) else if j.val = 2 then .mul (.generator 2) (.mul (.generator 0) (.generator 2)) else if j.val = 3 then .mul (.generator 1) (.generator 0) else if j.val = 4 then .generator 0 else if j.val = 5 then .mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)) else .mul (.generator 0) (.mul (.inv (.generator 1)) (.mul (.generator 2) (.mul (.generator 1) (.generator 0))))

private def backwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 7) :=
  if j.val = 0 then .generator 4 else if j.val = 1 then .mul (.generator 3) (.generator 4) else .mul (.generator 3) (.mul (.generator 6) (.inv (.generator 3)))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow4TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow4TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop5CatalogueBinding
end

end

section

/-! Selected retained top6 / TransGrp 3.6.5 entry (8,24).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop6CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 5, 3, 4, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 4, 5, 3, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 2, 1, 4, 3, 5, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 1, 4, 3, 5, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 5) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else if j.val = 2 then catalogueGenerator2 else if j.val = 3 then catalogueGenerator3 else catalogueGenerator4

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 7, 1, 2, 5, 6, 4, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 3, 7, 6, 4, 5, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 5) : FiniteGeneratorWord (Fin 5) :=
  if j.val = 0 then .generator 4 else if j.val = 1 then .mul (.generator 3) (.generator 1) else if j.val = 2 then .generator 1 else if j.val = 3 then .generator 0 else .mul (.generator 0) (.mul (.generator 1) (.generator 2))

private def backwardWord (j : Fin 5) : FiniteGeneratorWord (Fin 5) :=
  if j.val = 0 then .generator 3 else if j.val = 1 then .generator 2 else if j.val = 2 then .mul (.generator 2) (.mul (.generator 3) (.generator 4)) else if j.val = 3 then .mul (.generator 1) (.generator 2) else .generator 0

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow8TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow8TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop6CatalogueBinding
end

end

section

/-! Selected retained top7 / TransGrp 3.6.5 entry (8,41).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop7CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 5, 3, 4, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 4, 5, 3, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 1, 0, 4, 5, 6, 3, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 1, 0, 6, 3, 4, 5, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 5) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else if j.val = 2 then catalogueGenerator2 else if j.val = 3 then catalogueGenerator3 else catalogueGenerator4

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 7, 1, 2, 6, 5, 3, 4] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 3, 6, 7, 5, 4, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 7) : FiniteGeneratorWord (Fin 5) :=
  if j.val = 0 then .mul (.generator 4) (.mul (.generator 4) (.mul (.generator 3) (.inv (.generator 4)))) else if j.val = 1 then .mul (.generator 3) (.mul (.generator 1) (.mul (.generator 4) (.generator 4))) else if j.val = 2 then .mul (.generator 4) (.generator 4) else if j.val = 3 then .mul (.generator 3) (.mul (.inv (.generator 4)) (.mul (.generator 3) (.inv (.generator 4)))) else if j.val = 4 then .mul (.generator 1) (.mul (.generator 4) (.generator 4)) else if j.val = 5 then .mul (.generator 0) (.mul (.generator 3) (.mul (.inv (.generator 4)) (.mul (.generator 3) (.inv (.generator 4))))) else .mul (.generator 1) (.generator 2)

private def backwardWord (j : Fin 5) : FiniteGeneratorWord (Fin 7) :=
  if j.val = 0 then .mul (.generator 3) (.generator 5) else if j.val = 1 then .mul (.generator 2) (.generator 4) else if j.val = 2 then .mul (.generator 2) (.mul (.generator 4) (.generator 6)) else if j.val = 3 then .mul (.generator 1) (.generator 4) else .mul (.generator 0) (.mul (.generator 1) (.mul (.generator 3) (.generator 4)))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow9TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow9TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop7CatalogueBinding
end

end

section

/-! Selected retained top8 / TransGrp 3.6.5 entry (8,45).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop8CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 3, 4, 5, 6, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 3, 4, 5, 6, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 1, 2, 4, 3, 5, 6, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 1, 2, 4, 3, 5, 6, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 4) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else if j.val = 2 then catalogueGenerator2 else catalogueGenerator3

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 1, 2, 7, 3, 4, 5, 6] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 1, 2, 4, 5, 6, 7, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 8) : FiniteGeneratorWord (Fin 4) :=
  if j.val = 0 then .mul (.generator 0) (.mul (.generator 3) (.mul (.generator 0) (.mul (.generator 2) (.mul (.generator 0) (.mul (.generator 3) (.inv (.generator 1))))))) else if j.val = 1 then .mul (.generator 3) (.mul (.inv (.generator 1)) (.generator 3)) else if j.val = 2 then .mul (.generator 2) (.mul (.generator 3) (.mul (.generator 0) (.mul (.generator 2) (.generator 3)))) else if j.val = 3 then .mul (.generator 3) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.mul (.generator 1) (.generator 3)))) else if j.val = 4 then .mul (.generator 1) (.generator 0) else if j.val = 5 then .mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)) else if j.val = 6 then .mul (.generator 1) (.mul (.generator 0) (.inv (.generator 1))) else .mul (.generator 0) (.mul (.inv (.generator 1)) (.mul (.generator 3) (.mul (.inv (.generator 1)) (.generator 2))))

private def backwardWord (j : Fin 4) : FiniteGeneratorWord (Fin 8) :=
  if j.val = 0 then .mul (.generator 5) (.generator 6) else if j.val = 1 then .mul (.generator 6) (.generator 4) else if j.val = 2 then .mul (.generator 0) (.mul (.generator 3) (.mul (.generator 4) (.generator 5))) else .mul (.generator 0) (.mul (.generator 3) (.mul (.generator 7) (.mul (.inv (.generator 1)) (.mul (.generator 3) (.inv (.generator 4))))))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameTop8TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameTop8TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop8CatalogueBinding
end

end

section

/-! Selected retained top9 / TransGrp 3.6.5 entry (8,46).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop9CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 3, 4, 5, 6, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 3, 4, 5, 6, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 1, 2, 4, 3, 5, 6, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 1, 2, 4, 3, 5, 6, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 6, 5, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 2, 1, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 4) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else if j.val = 2 then catalogueGenerator2 else catalogueGenerator3

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 1, 2, 7, 3, 4, 5, 6] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 1, 2, 4, 5, 6, 7, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 8) : FiniteGeneratorWord (Fin 4) :=
  if j.val = 0 then .mul (.generator 1) (.mul (.generator 0) (.mul (.generator 3) (.generator 3))) else if j.val = 1 then .mul (.generator 3) (.mul (.generator 1) (.inv (.generator 3))) else if j.val = 2 then .mul (.generator 3) (.mul (.generator 0) (.inv (.generator 3))) else if j.val = 3 then .mul (.generator 0) (.mul (.generator 2) (.mul (.generator 0) (.mul (.generator 3) (.generator 3)))) else if j.val = 4 then .mul (.generator 1) (.generator 0) else if j.val = 5 then .mul (.inv (.generator 1)) (.mul (.generator 0) (.generator 1)) else if j.val = 6 then .mul (.generator 1) (.mul (.generator 0) (.inv (.generator 1))) else .mul (.generator 2) (.mul (.generator 1) (.mul (.generator 3) (.mul (.generator 0) (.generator 1))))

private def backwardWord (j : Fin 4) : FiniteGeneratorWord (Fin 8) :=
  if j.val = 0 then .mul (.generator 5) (.generator 6) else if j.val = 1 then .mul (.generator 6) (.generator 4) else if j.val = 2 then .mul (.generator 0) (.mul (.generator 3) (.mul (.generator 4) (.generator 5))) else .mul (.generator 3) (.mul (.generator 4) (.mul (.inv (.generator 1)) (.inv (.generator 7))))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameTop9TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameTop9TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop9CatalogueBinding
end

end

section

/-! Selected retained top10 / TransGrp 3.6.5 entry (8,47).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop10CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 7, 3, 4, 5, 6, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 0, 1, 3, 4, 5, 6, 2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 2, 1, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 1, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else catalogueGenerator2

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 1, 2, 7, 3, 4, 5, 6] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 1, 2, 4, 5, 6, 7, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 9) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.generator 2) (.mul (.generator 0) (.mul (.generator 1) (.mul (.generator 0) (.mul (.generator 0) (.generator 2))))) else if j.val = 1 then .mul (.generator 2) (.mul (.generator 1) (.mul (.generator 0) (.mul (.generator 0) (.mul (.generator 1) (.generator 2))))) else if j.val = 2 then .mul (.generator 2) (.mul (.generator 0) (.mul (.generator 0) (.mul (.generator 1) (.mul (.generator 0) (.mul (.generator 0) (.mul (.generator 1) (.generator 2))))))) else if j.val = 3 then .mul (.generator 0) (.mul (.generator 0) (.mul (.generator 1) (.generator 0))) else if j.val = 4 then .mul (.generator 0) (.mul (.generator 0) (.mul (.generator 1) (.mul (.generator 0) (.mul (.generator 0) (.generator 1))))) else if j.val = 5 then .mul (.generator 1) (.mul (.generator 0) (.mul (.generator 0) (.generator 1))) else if j.val = 6 then .mul (.inv (.generator 0)) (.mul (.generator 1) (.generator 0)) else if j.val = 7 then .mul (.generator 2) (.mul (.generator 0) (.mul (.generator 0) (.mul (.generator 1) (.mul (.generator 0) (.mul (.generator 0) (.generator 2)))))) else .mul (.generator 0) (.mul (.generator 2) (.inv (.generator 0)))

private def backwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 9) :=
  if j.val = 0 then .mul (.generator 6) (.inv (.generator 3)) else if j.val = 1 then .mul (.generator 5) (.mul (.generator 6) (.generator 3)) else .mul (.generator 3) (.mul (.generator 6) (.mul (.generator 7) (.mul (.generator 8) (.inv (.generator 3)))))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameTop10TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameTop10TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop10CatalogueBinding
end

end

section

/-! Selected retained top11 / TransGrp 3.6.5 entry (8,12).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop11CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 3, 4, 5, 6, 7, 0, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[6, 7, 0, 1, 2, 3, 4, 5] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 1, 7, 4, 6, 5, 3, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 1, 0, 6, 3, 5, 4, 2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else catalogueGenerator1

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 4, 7, 3, 2, 6, 5, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 7, 4, 3, 1, 6, 5, 2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 2) :=
  if j.val = 0 then .mul (.generator 0) (.generator 0) else if j.val = 1 then .inv (.generator 1) else .mul (.inv (.generator 1)) (.mul (.inv (.generator 0)) (.generator 1))

private def backwardWord (j : Fin 2) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.inv (.generator 1)) (.mul (.inv (.generator 2)) (.generator 1)) else .inv (.generator 1)

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow20TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow20TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop11CatalogueBinding
end

end

section

/-! Selected retained top12 / TransGrp 3.6.5 entry (8,32).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop12CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 5, 3, 4, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 4, 5, 3, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 4, 3, 2, 1, 5, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 4, 3, 2, 1, 5, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 5) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else if j.val = 2 then catalogueGenerator2 else if j.val = 3 then catalogueGenerator3 else catalogueGenerator4

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 5, 1, 4, 2, 3, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 4, 5, 3, 1, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 5) : FiniteGeneratorWord (Fin 5) :=
  if j.val = 0 then .mul (.inv (.generator 3)) (.mul (.generator 4) (.generator 3)) else if j.val = 1 then .generator 4 else if j.val = 2 then .mul (.generator 0) (.mul (.inv (.generator 3)) (.mul (.generator 4) (.mul (.generator 1) (.generator 3)))) else if j.val = 3 then .generator 3 else .mul (.generator 2) (.mul (.inv (.generator 3)) (.mul (.generator 4) (.generator 3)))

private def backwardWord (j : Fin 5) : FiniteGeneratorWord (Fin 5) :=
  if j.val = 0 then .mul (.generator 3) (.mul (.generator 2) (.mul (.generator 4) (.inv (.generator 3)))) else if j.val = 1 then .mul (.inv (.generator 3)) (.mul (.generator 2) (.mul (.generator 4) (.generator 3))) else if j.val = 2 then .mul (.generator 0) (.generator 4) else if j.val = 3 then .generator 3 else .generator 1

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow21TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow21TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop12CatalogueBinding
end

end

section

/-! Selected retained top13 / TransGrp 3.6.5 entry (8,38).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop13CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 1, 2, 7, 4, 5, 6, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 1, 2, 7, 4, 5, 6, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 3, 5, 6, 4, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 3, 6, 4, 5, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else catalogueGenerator2

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 4, 1, 5, 2, 6, 3, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 4, 6, 1, 3, 5, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 6) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.generator 1) (.mul (.generator 0) (.generator 1)) else if j.val = 1 then .mul (.generator 2) (.mul (.generator 1) (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 2))))) else if j.val = 2 then .mul (.inv (.generator 2)) (.mul (.generator 1) (.mul (.generator 0) (.mul (.generator 1) (.generator 2)))) else if j.val = 3 then .generator 0 else if j.val = 4 then .generator 2 else .mul (.generator 0) (.mul (.inv (.generator 2)) (.mul (.generator 1) (.mul (.generator 0) (.generator 2))))

private def backwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 6) :=
  if j.val = 0 then .generator 3 else if j.val = 1 then .mul (.generator 0) (.mul (.generator 3) (.mul (.generator 4) (.mul (.generator 5) (.inv (.generator 4))))) else .generator 4

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameTop13TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameTop13TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop13CatalogueBinding
end

end

section

/-! Selected retained top14 / TransGrp 3.6.5 entry (8,23).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop14CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 3, 4, 5, 6, 7, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 0, 1, 2, 3, 4, 5, 6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 1, 7, 4, 6, 5, 3, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 1, 0, 6, 3, 5, 4, 2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else catalogueGenerator1

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 4, 7, 3, 6, 2, 5, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 7, 5, 3, 1, 6, 4, 2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 2) :=
  if j.val = 0 then .mul (.generator 0) (.mul (.generator 0) (.mul (.generator 0) (.generator 0))) else if j.val = 1 then .inv (.generator 0) else .mul (.inv (.generator 0)) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.generator 0)))

private def backwardWord (j : Fin 2) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .inv (.generator 1) else .mul (.inv (.generator 1)) (.mul (.inv (.generator 1)) (.mul (.generator 2) (.generator 1)))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow23TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow23TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop14CatalogueBinding
end

end

section

/-! Selected retained top15 / TransGrp 3.6.5 entry (8,39).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop15CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 5, 3, 4, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 4, 5, 3, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[5, 2, 4, 1, 3, 0, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[5, 3, 1, 4, 2, 0, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 5) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else if j.val = 2 then catalogueGenerator2 else if j.val = 3 then catalogueGenerator3 else catalogueGenerator4

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 5, 1, 4, 2, 3, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 4, 5, 3, 1, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 5) : FiniteGeneratorWord (Fin 5) :=
  if j.val = 0 then .mul (.generator 3) (.mul (.generator 4) (.mul (.generator 3) (.generator 4))) else if j.val = 1 then .mul (.generator 4) (.generator 4) else if j.val = 2 then .mul (.generator 0) (.mul (.generator 3) (.mul (.generator 2) (.mul (.generator 4) (.mul (.generator 3) (.generator 4))))) else if j.val = 3 then .mul (.inv (.generator 3)) (.mul (.inv (.generator 4)) (.generator 2)) else .mul (.generator 4) (.mul (.generator 4) (.mul (.generator 3) (.generator 4)))

private def backwardWord (j : Fin 5) : FiniteGeneratorWord (Fin 5) :=
  if j.val = 0 then .mul (.generator 0) (.mul (.generator 4) (.mul (.generator 3) (.mul (.generator 2) (.mul (.generator 3) (.generator 4))))) else if j.val = 1 then .mul (.generator 0) (.mul (.generator 3) (.mul (.generator 2) (.generator 3))) else if j.val = 2 then .mul (.generator 0) (.mul (.generator 3) (.mul (.generator 3) (.mul (.generator 4) (.mul (.generator 3) (.mul (.generator 3) (.generator 4)))))) else if j.val = 3 then .mul (.generator 4) (.mul (.generator 3) (.mul (.generator 4) (.inv (.generator 3)))) else .mul (.generator 0) (.mul (.generator 3) (.mul (.generator 4) (.inv (.generator 3))))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameTop15TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameTop15TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop15CatalogueBinding
end

end

section

/-! Selected retained top16 / TransGrp 3.6.5 entry (8,40).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop16CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 1, 2, 7, 0, 5, 6, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 1, 2, 7, 0, 5, 6, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 3, 5, 6, 4, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 3, 6, 4, 5, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 2, 1, 7, 4, 6, 5, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 1, 7, 4, 6, 5, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 4) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else if j.val = 2 then catalogueGenerator2 else catalogueGenerator3

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 4, 1, 5, 2, 6, 3, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 4, 6, 1, 3, 5, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 5) : FiniteGeneratorWord (Fin 4) :=
  if j.val = 0 then .mul (.generator 0) (.mul (.generator 2) (.mul (.generator 0) (.inv (.generator 2)))) else if j.val = 1 then .mul (.generator 2) (.mul (.generator 0) (.mul (.generator 2) (.mul (.generator 0) (.generator 2)))) else if j.val = 2 then .mul (.inv (.generator 2)) (.mul (.generator 0) (.generator 2)) else if j.val = 3 then .mul (.generator 3) (.mul (.generator 1) (.generator 2)) else .mul (.generator 2) (.generator 3)

private def backwardWord (j : Fin 4) : FiniteGeneratorWord (Fin 5) :=
  if j.val = 0 then .mul (.generator 0) (.mul (.generator 1) (.generator 2)) else if j.val = 1 then .mul (.generator 0) (.mul (.generator 4) (.mul (.generator 3) (.mul (.generator 3) (.generator 4)))) else if j.val = 2 then .mul (.generator 4) (.mul (.generator 3) (.mul (.generator 2) (.mul (.generator 4) (.inv (.generator 3))))) else .mul (.generator 3) (.mul (.generator 2) (.mul (.generator 4) (.inv (.generator 3))))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameTop16TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameTop16TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop16CatalogueBinding
end

end

section

/-! Selected retained top17 / TransGrp 3.6.5 entry (8,44).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop17CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 1, 2, 7, 4, 5, 6, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 1, 2, 7, 4, 5, 6, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 1, 2, 4, 3, 5, 6, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 1, 2, 4, 3, 5, 6, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 7, 4, 5, 6, 3, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 0, 1, 6, 3, 4, 5, 2] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else catalogueGenerator2

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 4, 1, 5, 2, 6, 3, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 2, 4, 6, 1, 3, 5, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 6) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.generator 1) (.mul (.generator 0) (.generator 1)) else if j.val = 1 then .mul (.generator 2) (.mul (.generator 1) (.mul (.generator 0) (.mul (.generator 1) (.inv (.generator 2))))) else if j.val = 2 then .mul (.inv (.generator 2)) (.mul (.generator 0) (.generator 2)) else if j.val = 3 then .generator 0 else if j.val = 4 then .mul (.generator 0) (.mul (.generator 2) (.generator 0)) else .mul (.generator 2) (.mul (.generator 1) (.inv (.generator 2)))

private def backwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 6) :=
  if j.val = 0 then .generator 3 else if j.val = 1 then .mul (.generator 0) (.mul (.generator 3) (.mul (.inv (.generator 4)) (.mul (.generator 5) (.generator 4)))) else .mul (.generator 0) (.mul (.generator 3) (.generator 4))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameTop17TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameTop17TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop17CatalogueBinding
end

end

section

/-! Selected retained top18 / TransGrp 3.6.5 entry (8,25).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop18CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 5, 3, 4, 6, 2, 0, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[6, 0, 5, 2, 3, 1, 4, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 4) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else if j.val = 2 then catalogueGenerator2 else catalogueGenerator3

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 2, 5, 3, 4, 6, 1, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 6, 1, 3, 4, 2, 5, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 2) : FiniteGeneratorWord (Fin 4) :=
  if j.val = 0 then .mul (.generator 3) (.mul (.generator 3) (.generator 2)) else .generator 1

private def backwardWord (j : Fin 4) : FiniteGeneratorWord (Fin 2) :=
  if j.val = 0 then .mul (.generator 0) (.mul (.generator 1) (.mul (.inv (.generator 0)) (.generator 1))) else if j.val = 1 then .generator 1 else if j.val = 2 then .mul (.inv (.generator 0)) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.mul (.generator 0) (.generator 0)))) else .mul (.generator 0) (.mul (.generator 1) (.mul (.generator 0) (.mul (.generator 0) (.generator 0))))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top18Generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top18Generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop18CatalogueBinding
end

end

section

/-! Selected retained top19 / TransGrp 3.6.5 entry (8,36).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop19CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 5, 3, 4, 6, 2, 0, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[6, 0, 5, 2, 3, 1, 4, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 5, 3, 4, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 4, 5, 3, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 5) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else if j.val = 2 then catalogueGenerator2 else if j.val = 3 then catalogueGenerator3 else catalogueGenerator4

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 2, 5, 3, 4, 6, 1, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 6, 1, 3, 4, 2, 5, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 5) :=
  if j.val = 0 then .mul (.generator 3) (.mul (.generator 3) (.generator 2)) else if j.val = 1 then .mul (.generator 1) (.mul (.generator 4) (.generator 3)) else .generator 1

private def backwardWord (j : Fin 5) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.generator 0) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 2))) else if j.val = 1 then .generator 2 else if j.val = 2 then .mul (.inv (.generator 0)) (.mul (.inv (.generator 0)) (.mul (.generator 2) (.mul (.generator 0) (.generator 0)))) else if j.val = 3 then .mul (.generator 0) (.mul (.generator 2) (.mul (.generator 0) (.mul (.generator 0) (.generator 0)))) else .mul (.inv (.generator 0)) (.mul (.generator 1) (.generator 2))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow27TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow27TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop19CatalogueBinding
end

end

section

/-! Selected retained top20 / TransGrp 3.6.5 entry (8,48).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop20CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 2, 1, 4, 3, 6, 5, 0] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 7, 0, 5, 6, 3, 4, 1] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 5, 6, 7, 0, 1, 2, 3] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator3 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 5, 3, 4, 6, 2, 0, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[6, 0, 5, 2, 3, 1, 4, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator4 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 0, 5, 3, 4, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[2, 0, 1, 4, 5, 3, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator5 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 0, 2, 3, 5, 4, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[1, 0, 2, 3, 5, 4, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 6) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else if j.val = 2 then catalogueGenerator2 else if j.val = 3 then catalogueGenerator3 else if j.val = 4 then catalogueGenerator4 else catalogueGenerator5

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 3, 2, 5, 7, 4, 1, 6] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 6, 2, 1, 5, 3, 7, 4] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 6) :=
  if j.val = 0 then .mul (.generator 5) (.mul (.inv (.generator 3)) (.mul (.generator 2) (.generator 4))) else if j.val = 1 then .mul (.generator 3) (.mul (.generator 4) (.mul (.generator 3) (.mul (.generator 5) (.mul (.generator 3) (.generator 4))))) else .mul (.generator 0) (.generator 2)

private def backwardWord (j : Fin 6) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.inv (.generator 0)) (.mul (.generator 1) (.mul (.generator 2) (.mul (.generator 1) (.generator 0)))) else if j.val = 1 then .mul (.generator 1) (.mul (.generator 2) (.generator 1)) else if j.val = 2 then .mul (.generator 1) (.mul (.generator 0) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 1)))) else if j.val = 3 then .mul (.generator 0) (.mul (.generator 1) (.mul (.inv (.generator 0)) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.mul (.generator 0) (.generator 1))))))) else if j.val = 4 then .mul (.generator 0) (.mul (.generator 0) (.mul (.generator 0) (.mul (.generator 1) (.mul (.inv (.generator 0)) (.mul (.inv (.generator 0)) (.mul (.generator 2) (.generator 1))))))) else .mul (.generator 2) (.mul (.inv (.generator 0)) (.mul (.generator 1) (.mul (.generator 0) (.generator 2))))

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top20Generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top20Generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop20CatalogueBinding
end

end

section

/-! Selected retained top21 / TransGrp 3.6.5 entry (8,37).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop21CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 3, 4, 5, 7, 6, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 0, 1, 2, 3, 4, 6, 5] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 3, 5, 0, 2, 4, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[3, 0, 4, 1, 5, 2, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[5, 2, 1, 4, 3, 0, 7, 6] : Array (Fin 8))[x.val]!
  invFun x := (#[5, 2, 1, 4, 3, 0, 7, 6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else catalogueGenerator2

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 6, 3, 4, 2, 1, 7, 5] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 5, 4, 2, 3, 7, 1, 6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.inv (.generator 1)) (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 0)))) else if j.val = 1 then .mul (.generator 1) (.mul (.generator 0) (.mul (.generator 0) (.mul (.generator 2) (.mul (.generator 0) (.generator 1))))) else .generator 2

private def backwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.inv (.generator 0)) (.mul (.generator 2) (.mul (.generator 0) (.generator 1))) else if j.val = 1 then .mul (.generator 0) (.mul (.generator 1) (.mul (.generator 0) (.mul (.generator 2) (.mul (.inv (.generator 0)) (.generator 1))))) else .generator 2

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow28TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow28TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop21CatalogueBinding
end

end

section

/-! Selected retained top22 / TransGrp 3.6.5 entry (8,43).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop22CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 3, 4, 5, 7, 6, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 0, 1, 2, 3, 4, 6, 5] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[2, 5, 1, 4, 0, 3, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[4, 2, 0, 5, 3, 1, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator2 : Equiv.Perm (Fin 8) where
  toFun x := (#[5, 2, 1, 4, 3, 0, 7, 6] : Array (Fin 8))[x.val]!
  invFun x := (#[5, 2, 1, 4, 3, 0, 7, 6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 3) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else if j.val = 1 then catalogueGenerator1 else catalogueGenerator2

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 6, 3, 4, 2, 1, 7, 5] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 5, 4, 2, 3, 7, 1, 6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.inv (.generator 1)) (.mul (.inv (.generator 1)) (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 0))))) else if j.val = 1 then .mul (.generator 0) (.mul (.generator 1) (.mul (.generator 2) (.mul (.generator 0) (.mul (.generator 2) (.inv (.generator 0)))))) else .generator 2

private def backwardWord (j : Fin 3) : FiniteGeneratorWord (Fin 3) :=
  if j.val = 0 then .mul (.inv (.generator 0)) (.mul (.generator 2) (.mul (.generator 0) (.mul (.generator 1) (.generator 1)))) else if j.val = 1 then .mul (.generator 0) (.mul (.generator 0) (.mul (.generator 1) (.mul (.generator 2) (.mul (.generator 0) (.generator 0))))) else .generator 2

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    PrimitiveAffineEightFrameRow29TopCertificate.generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range PrimitiveAffineEightFrameRow29TopCertificate.generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop22CatalogueBinding
end

end

section

/-! Selected retained top23 / TransGrp 3.6.5 entry (8,49).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop23CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 3, 4, 5, 6, 0, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[6, 0, 1, 2, 3, 4, 5, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 1, 2, 3, 4, 6, 7, 5] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 1, 2, 3, 4, 7, 5, 6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else catalogueGenerator1

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 1, 2, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 1, 2, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 2) : FiniteGeneratorWord (Fin 2) :=
  if j.val = 0 then .generator 0 else .generator 1

private def backwardWord (j : Fin 2) : FiniteGeneratorWord (Fin 2) :=
  if j.val = 0 then .generator 0 else .generator 1

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top23Generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top23Generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop23CatalogueBinding
end

end

section

/-! Selected retained top24 / TransGrp 3.6.5 entry (8,50).
Both actual generator inclusions are checked pointwise by the Lean kernel.
This states no catalogue completeness, frame bound, or normal bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Pointwise
namespace SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop24CatalogueBinding

private def catalogueGenerator0 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 2, 3, 4, 5, 6, 7, 0] : Array (Fin 8))[x.val]!
  invFun x := (#[7, 0, 1, 2, 3, 4, 5, 6] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def catalogueGenerator1 : Equiv.Perm (Fin 8) where
  toFun x := (#[1, 0, 2, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[1, 0, 2, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def catalogueGenerators (j : Fin 2) : Equiv.Perm (Fin 8) :=
  if j.val = 0 then catalogueGenerator0 else catalogueGenerator1

def catalogueAction : Subgroup (Equiv.Perm (Fin 8)) :=
  Subgroup.closure (Set.range catalogueGenerators)

def conjugator : Equiv.Perm (Fin 8) where
  toFun x := (#[0, 1, 2, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  invFun x := (#[0, 1, 2, 3, 4, 5, 6, 7] : Array (Fin 8))[x.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def forwardWord (j : Fin 2) : FiniteGeneratorWord (Fin 2) :=
  if j.val = 0 then .generator 0 else .generator 1

private def backwardWord (j : Fin 2) : FiniteGeneratorWord (Fin 2) :=
  if j.val = 0 then .generator 0 else .generator 1

def certificate : FiniteGeneratorEquivWordCertificate (MulAut.conj conjugator)
    Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top24Generators catalogueGenerators where
  forward := {
    words := forwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }
  backward := {
    words := backwardWord
    equations := by
      intro j
      fin_cases j <;> ext x <;> revert x <;> decide +kernel }

theorem literal_conjugated_eq :
    MulAut.conj conjugator • Subgroup.closure (Set.range Non2UnipotentPrefixFiniteMenu.PrimitiveAffineImprimitiveBlockTransfer.DegreeTwoPairedEightSharedTops.top24Generators) =
      catalogueAction := certificate.map_closure_eq

end SymmetricSubgroupAsymptotics.PrimitiveAffineEightTop24CatalogueBinding
end

end
