import CFSG.Blueprint.Chevalley
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoCoordinateBase
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.NormTwo.CFSGNormTwoCoordinateCartan

/-! The native Axiom Chevalley reflection-orbit roots and the ORIGINAL
norm-two lattice roots have the SAME literal integer vectors. No finite
root census, model recognition, or order comparison is used. This is the
root-label seam for the E6/E7/E8 canonical-to-native group connector. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace SymmetricSubgroupAsymptotics.TauCetiAxiomNormTwoRootLabels
open CFSG.Blueprint.Chevalley CFSGIntegerMatrixPairing CFSGNormTwoRootPairing

variable (τ : Tag) (hs : τ.cartan.transpose = τ.cartan)
    (hd : ∀ i, τ.cartan i i = 2)

include hs in
private theorem coordinate_pairing (i : Fin τ.rank) (v : Fin τ.rank → ℤ) :
    integerPairing τ.cartan v (Pi.single i 1) = ∑ j, τ.cartan i j * v j := by
  rw [integer_symmetric τ.cartan hs v (Pi.single i 1)]
  simp [integerPairing, Matrix.toBilin'_apply, Pi.single_apply]

include hs in
/-- The native reflection and original lattice reflection are literally
identical, with the Cartan transpose accounted for by symmetry. -/
theorem reflect_eq (i : Fin τ.rank) (v : Fin τ.rank → ℤ) :
    CFSG.Blueprint.Chevalley.reflect τ i v =
      CFSGNormTwoLatticeReflections.reflection (integerPairing τ.cartan) (Pi.single i 1) v := by
  simp only [CFSG.Blueprint.Chevalley.reflect, CFSGNormTwoLatticeReflections.reflection,
    coordinate_pairing τ hs]

include hs hd in
/-- Every native inductively generated root is an actual norm-two vector. -/
theorem native_root_norm {v : Fin τ.rank → ℤ} (hv : IsRoot τ v) :
    integerPairing τ.cartan v v = 2 := by
  induction hv with
  | basis i => simpa only [integerPairing, Matrix.toBilin'_single] using hd i
  | @reflect i v hv ih =>
    rw [reflect_eq τ hs]
    exact (CFSGNormTwoLatticeReflections.norm_reflection (integerPairing τ.cartan)
      (integer_symmetric τ.cartan hs) (Pi.single i 1) v
      (by simpa only [integerPairing, Matrix.toBilin'_single] using hd i)).trans ih

include hs in
private theorem native_reflect_neg (i : Fin τ.rank) (v : Fin τ.rank → ℤ) :
    CFSG.Blueprint.Chevalley.reflect τ i (-v) =
      -CFSG.Blueprint.Chevalley.reflect τ i v := by
  rw [reflect_eq τ hs, reflect_eq τ hs]
  simp only [CFSGNormTwoLatticeReflections.reflection, map_neg, LinearMap.neg_apply, neg_smul]
  abel

include hs hd in
/-- Negation closure follows from the inductive native presentation,
without importing a root-list certificate. -/
theorem native_root_neg {v : Fin τ.rank → ℤ} (hv : IsRoot τ v) : IsRoot τ (-v) := by
  induction hv with
  | basis i =>
    have he : CFSG.Blueprint.Chevalley.reflect τ i (Pi.single i 1) =
        -(Pi.single i 1 : Fin τ.rank → ℤ) := by
      rw [reflect_eq τ hs]
      simp only [CFSGNormTwoLatticeReflections.reflection,
        show integerPairing τ.cartan (Pi.single i 1) (Pi.single i 1) = 2 from by
          simpa only [integerPairing, Matrix.toBilin'_single] using hd i, two_smul]
      abel
    rw [← he]
    exact .reflect i (.basis i)
  | @reflect i v hv ih =>
    rw [← native_reflect_neg τ hs]
    exact .reflect i ih

variable (hp : (rationalMatrix τ.cartan).PosDef)
    (ho : ∀ i j, i ≠ j → τ.cartan i j ≤ 0)
    [fr : Fintype (Roots τ.cartan)] [dr : DecidableEq (Roots τ.cartan)]
    [red : (rootPairing τ.cartan hs hp).IsReduced]

include hs hd hp ho fr dr red in
/-- Every original norm-two root lies in the native simple-reflection
orbit. The proof uses root-base reflection induction, not root enumeration. -/
theorem original_root_native (k : Roots τ.cartan) : IsRoot τ k.val := by
  let b := coordinateBase τ.cartan hd hs hp ho
  let s := coordinateIndexEquiv τ.cartan hd hs hp ho
  apply b.induction_reflect k
  · intro a ha
    change IsRoot τ (a.val - integerPairing τ.cartan a.val a.val • a.val)
    have hn : a.val - integerPairing τ.cartan a.val a.val • a.val = -a.val := by
      rw [a.property, two_smul]
      abel
    rw [hn]
    exact native_root_neg τ hs hd ha
  · intro a ha
    obtain ⟨i, hi⟩ := s.surjective ⟨a, ha⟩
    have hi' : coordinateRoot τ.cartan hd i = a := congrArg Subtype.val hi
    rw [← hi']
    exact .basis i
  · intro a j ha hj
    obtain ⟨i, hi⟩ := s.surjective ⟨j, hj⟩
    have hi' : coordinateRoot τ.cartan hd i = j := congrArg Subtype.val hi
    subst j
    change IsRoot τ (CFSGNormTwoLatticeReflections.reflection
      (integerPairing τ.cartan) (Pi.single i 1) a.val)
    rw [← reflect_eq τ hs]
    exact .reflect i ha

/-- Exact native/original root-label equality on literal vectors. -/
def rootEquiv : Roots τ.cartan ≃ {v : Fin τ.rank → ℤ // IsRoot τ v} where
  toFun k := ⟨k.val, original_root_native τ hs hd hp ho k⟩
  invFun k := ⟨k.val, native_root_norm τ hs hd k.property⟩
  left_inv k := Subtype.ext rfl
  right_inv k := Subtype.ext rfl

theorem rootEquiv_val (k : Roots τ.cartan) :
    (rootEquiv τ hs hd hp ho k).val = k.val := rfl

include hs hd hp ho fr dr red in
theorem native_iff_norm (v : Fin τ.rank → ℤ) :
    IsRoot τ v ↔ integerPairing τ.cartan v v = 2 :=
  ⟨native_root_norm τ hs hd,
    fun h => original_root_native τ hs hd hp ho ⟨v, h⟩⟩

end SymmetricSubgroupAsymptotics.TauCetiAxiomNormTwoRootLabels
