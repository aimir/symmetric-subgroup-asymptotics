module

public import SymmetricSubgroupAsymptotics.GroupTheory.DerivedGeneratorWords
public import SymmetricSubgroupAsymptotics.Certificates.Action16.DataChunk000To040
section

@[expose] public section

/-! Original-generator square certificates on the literal 16T1082 closure.
The finite point equations are checked by the kernel. No order, catalogue
coverage, or ambient symmetric-group derived membership is inferred. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerived16T1082

def squareWords : Fin 6 → DerivedGeneratorWord (Fin 6) :=
  ![.one, .one, .one, .one,
    .mul (.comm 2 4) (.comm 4 5),
    .mul (.comm 0 3) (.comm 0 4)]

theorem squareWords_pointwise : ∀ (i : Fin 6) (x : Fin 16),
    BinaryActionData16.node1082Generators i (BinaryActionData16.node1082Generators i x) =
      (squareWords i).eval BinaryActionData16.node1082Generators x := by
  decide +kernel

theorem evaluationKernel_eq_commutator :
    (primeAbelianizationGroupMap 2
      (Subgroup.closure (Set.range BinaryActionData16.node1082Generators))).ker =
      commutator (Subgroup.closure (Set.range BinaryActionData16.node1082Generators)) :=
  binaryEvaluationKernel_permClosure_eq_commutator_of_pointwise
    BinaryActionData16.node1082Generators squareWords squareWords_pointwise

end SymmetricSubgroupAsymptotics.BinaryCarrierDerived16T1082

end

end

section

@[expose] public section

/-! Original-generator square certificates on the literal 16T1083 closure.
The finite point equations are checked by the kernel. No order, catalogue
coverage, or ambient symmetric-group derived membership is inferred. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerived16T1083

def squareWords : Fin 7 → DerivedGeneratorWord (Fin 7) :=
  ![.one, .one, .one, .one, .one,
    .mul (.comm 1 5) (.comm 2 4),
    .comm 1 6]

theorem squareWords_pointwise : ∀ (i : Fin 7) (x : Fin 16),
    BinaryActionData16.node1083Generators i (BinaryActionData16.node1083Generators i x) =
      (squareWords i).eval BinaryActionData16.node1083Generators x := by
  decide +kernel

theorem evaluationKernel_eq_commutator :
    (primeAbelianizationGroupMap 2
      (Subgroup.closure (Set.range BinaryActionData16.node1083Generators))).ker =
      commutator (Subgroup.closure (Set.range BinaryActionData16.node1083Generators)) :=
  binaryEvaluationKernel_permClosure_eq_commutator_of_pointwise
    BinaryActionData16.node1083Generators squareWords squareWords_pointwise

end SymmetricSubgroupAsymptotics.BinaryCarrierDerived16T1083

end

end

section

@[expose] public section

/-! Original-generator square certificates on the literal 16T1084 closure.
The finite point equations are checked by the kernel. No order, catalogue
coverage, or ambient symmetric-group derived membership is inferred. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerived16T1084

def squareWords : Fin 7 → DerivedGeneratorWord (Fin 7) :=
  ![.one,
    .comm 1 2,
    .one,
    .one,
    .one,
    .mul (.comm 1 5) (.comm 2 5),
    .comm 6 2]

theorem squareWords_pointwise : ∀ (i : Fin 7) (x : Fin 16),
    BinaryActionData16.node1084Generators i (BinaryActionData16.node1084Generators i x) =
      (squareWords i).eval BinaryActionData16.node1084Generators x := by
  decide +kernel

theorem evaluationKernel_eq_commutator :
    (primeAbelianizationGroupMap 2
      (Subgroup.closure (Set.range BinaryActionData16.node1084Generators))).ker =
      commutator (Subgroup.closure (Set.range BinaryActionData16.node1084Generators)) :=
  binaryEvaluationKernel_permClosure_eq_commutator_of_pointwise
    BinaryActionData16.node1084Generators squareWords squareWords_pointwise

end SymmetricSubgroupAsymptotics.BinaryCarrierDerived16T1084

end

end

section

@[expose] public section

/-! Original-generator square certificates on the literal 16T1332 closure.
The finite point equations are checked by the kernel. No order, catalogue
coverage, or ambient symmetric-group derived membership is inferred. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerived16T1332

def squareWords : Fin 5 → DerivedGeneratorWord (Fin 5) :=
  ![.one, .one,
    .mul (.comm 0 2) (.comm 1 2),
    .comm 1 2,
    .mul (.mul (.comm 0 4) (.comm 1 4)) (.comm 3 4)]

theorem squareWords_pointwise : ∀ (i : Fin 5) (x : Fin 16),
    BinaryActionData16.node1332Generators i (BinaryActionData16.node1332Generators i x) =
      (squareWords i).eval BinaryActionData16.node1332Generators x := by
  decide +kernel

theorem evaluationKernel_eq_commutator :
    (primeAbelianizationGroupMap 2
      (Subgroup.closure (Set.range BinaryActionData16.node1332Generators))).ker =
      commutator (Subgroup.closure (Set.range BinaryActionData16.node1332Generators)) :=
  binaryEvaluationKernel_permClosure_eq_commutator_of_pointwise
    BinaryActionData16.node1332Generators squareWords squareWords_pointwise

end SymmetricSubgroupAsymptotics.BinaryCarrierDerived16T1332

end

end

section

@[expose] public section

/-! Original-generator square certificates on the literal 16T1547 closure.
The finite point equations are checked by the kernel. No order, catalogue
coverage, or ambient symmetric-group derived membership is inferred. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymmetricSubgroupAsymptotics.BinaryCarrierDerived16T1547

def squareWords : Fin 6 → DerivedGeneratorWord (Fin 6) :=
  ![.mul (.comm 1 5) (.comm 2 3),
    .mul (.comm 1 5) (.comm 2 3),
    .one,
    .one,
    .mul (.comm 0 4) (.comm 3 1),
    .comm 2 3]

theorem squareWords_pointwise : ∀ (i : Fin 6) (x : Fin 16),
    BinaryActionData16.node1547Generators i (BinaryActionData16.node1547Generators i x) =
      (squareWords i).eval BinaryActionData16.node1547Generators x := by
  decide +kernel

theorem evaluationKernel_eq_commutator :
    (primeAbelianizationGroupMap 2
      (Subgroup.closure (Set.range BinaryActionData16.node1547Generators))).ker =
      commutator (Subgroup.closure (Set.range BinaryActionData16.node1547Generators)) :=
  binaryEvaluationKernel_permClosure_eq_commutator_of_pointwise
    BinaryActionData16.node1547Generators squareWords squareWords_pointwise

end SymmetricSubgroupAsymptotics.BinaryCarrierDerived16T1547

end

end
