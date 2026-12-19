import SymmetricSubgroupAsymptotics.GroupTheory.RepresentationCoinvariantFiniteCertificate
import SymmetricSubgroupAsymptotics.GroupTheory.RepresentationSelfDualNestedQuotient
import SymmetricSubgroupAsymptotics.GroupTheory.DualGeneratorSchurCapacity
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2SchurRowDegrees

/-!
# Finite certificates after removing fixed layers

A cyclic dual or a quotient of binary dimension at most two bounds each
nonfixed Schur row by one Schur dimension. The same bound survives adding
any number of pointwise fixed upper or lower layers. This inductive
certificate records those layers without requiring the whole dual to be cyclic.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped MonoidAlgebra

namespace SymmetricSubgroupAsymptotics

variable {G V : Type} [Group G] [AddCommGroup V] [Module (ZMod 2) V]
  (rho : Representation (ZMod 2) G V)

/-- A finite derivation of the one-Schur-dimension nonfixed bound. -/
inductive BinaryNestedQuotientNonfixedCertificate :
    (A B : Subrepresentation rho) → (A ≤ B) → Prop
  | cyclic (A B) (hAB : A ≤ B)
      (h : RepresentationGeneratedBy (nestedQuotientRepresentation A B hAB).dual 1) :
      BinaryNestedQuotientNonfixedCertificate A B hAB
  | small (A B) (hAB : A ≤ B)
      (h : Module.finrank (ZMod 2) (nestedQuotientRepresentation A B hAB).asModule ≤ 2) :
      BinaryNestedQuotientNonfixedCertificate A B hAB
  | fixedExtension (A C B) (hAC : A ≤ C) (hCB : C ≤ B)
      (hdisplacements : ∀ g v, v ∈ B → rho g v - v ∈ C)
      (previous : BinaryNestedQuotientNonfixedCertificate A C hAC) :
      BinaryNestedQuotientNonfixedCertificate A B (hAC.trans hCB)
  | fixedLowerExtension (A C B) (hAC : A ≤ C) (hCB : C ≤ B)
      (hdisplacements : ∀ g v, v ∈ C → rho g v - v ∈ A)
      (previous : BinaryNestedQuotientNonfixedCertificate C B hCB) :
      BinaryNestedQuotientNonfixedCertificate A B (hAC.trans hCB)

namespace BinaryNestedQuotientNonfixedCertificate

variable {rho}

theorem of_generated_or_small (A B : Subrepresentation rho) (hAB : A ≤ B)
    (h : RepresentationGeneratedBy (nestedQuotientRepresentation A B hAB).dual 1 ∨
      Module.finrank (ZMod 2) (nestedQuotientRepresentation A B hAB).asModule ≤ 2) :
    BinaryNestedQuotientNonfixedCertificate rho A B hAB :=
  h.elim (cyclic A B hAB) (small A B hAB)

end BinaryNestedQuotientNonfixedCertificate
end SymmetricSubgroupAsymptotics

end
