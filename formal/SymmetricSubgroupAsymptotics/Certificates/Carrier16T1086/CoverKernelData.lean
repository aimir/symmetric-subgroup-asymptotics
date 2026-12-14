module

public import SymmetricSubgroupAsymptotics.Certificates.Carrier16T1086.CoverKernelElementLiterals000

@[expose] public section

/-! Selected literal carrier data; all checks use the Lean kernel. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace SymmetricSubgroupAsymptotics.BinaryChart16T1086

def coverKernelElement (i : Fin 1) : Equiv.Perm (Fin 16) :=
  coverKernelElementLiteral0

def coverKernelGenerators (j : Fin 0) := coverKernelElement (#[][j.val]!)
def coverKernelNextTable (i : Fin 1) : Array (Fin 1) :=
  #[]
def coverKernelWordTable (i : Fin 1) : List (Fin 0) :=
  []

end SymmetricSubgroupAsymptotics.BinaryChart16T1086
