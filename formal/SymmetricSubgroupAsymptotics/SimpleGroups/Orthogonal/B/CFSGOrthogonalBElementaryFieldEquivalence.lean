import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBElementaryGroup
import SymmetricSubgroupAsymptotics.SimpleGroups.Orthogonal.B.CFSGOrthogonalBMatrixMaps
import SymmetricSubgroupAsymptotics.SimpleGroups.LieType.CFSGCenterQuotientEquiv

/-! Actual coefficient transport for the literal quadratic B root groups
and their FULL-centre quotients. Each root parameter and both polynomial
matrix coefficients are mapped by the given field homomorphism. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.CFSGOrthogonalBElementaryFieldEquivalence
open CFSGOrthogonalBSerreMatrices
variable {F K : Type} [Field F] [Field K]

def scalarUnitHom (f : F →+* K) (r : ℕ) : (Mat F r)ˣ →* (Mat K r)ˣ :=
  Units.map f.mapMatrix.toMonoidHom

theorem scalarUnitHom_root (f : F →+* K) (r : ℕ) (b : Bool) (i : Fin r) (t : F) :
    scalarUnitHom f r (rootTransvection F r b i t) =
      rootTransvection K r b i (f t) := by
  apply Units.ext
  change f.mapMatrix (1 + t • rootMatrix F r b i + t ^ 2 • rootSecond F r b i) = _
  have hr : f.mapMatrix (rootMatrix F r b i) = rootMatrix K r b i := by
    cases b
    · exact map_positive F r f i
    · exact map_negative F r f i
  have hs : f.mapMatrix (rootSecond F r b i) = rootSecond K r b i := by
    cases b
    · exact map_positiveSecond F r f i
    · exact map_negativeSecond F r f i
  have hm (a : F) (X : Mat F r) : f.mapMatrix (a • X) = f a • f.mapMatrix X := by
    ext j k
    change f (a * X j k) = f a * f (X j k)
    exact f.map_mul a (X j k)
  simp only [map_add, map_one, hm, hr, hs, map_pow, rootTransvection_val]

theorem scalarUnitHom_maps_elementary (f : F →+* K) (r : ℕ) :
    elementaryRootGroup F r ≤ (elementaryRootGroup K r).comap (scalarUnitHom f r) := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨b, i, t, rfl⟩
  change scalarUnitHom f r (rootTransvection F r b i t) ∈
    (elementaryRootGroup K r : Subgroup (Mat K r)ˣ)
  rw [scalarUnitHom_root]
  exact rootTransvection_mem K r b i (f t)

def scalarElementaryHom (f : F →+* K) (r : ℕ) :
    elementaryRootGroup F r →* elementaryRootGroup K r where
  toFun g := ⟨scalarUnitHom f r g.val, scalarUnitHom_maps_elementary f r g.property⟩
  map_one' := Subtype.ext ((scalarUnitHom f r).map_one)
  map_mul' g h := Subtype.ext ((scalarUnitHom f r).map_mul g.val h.val)

theorem scalar_inverse (e : F ≃+* K) (r : ℕ) (g : elementaryRootGroup F r) :
    scalarElementaryHom e.symm.toRingHom r (scalarElementaryHom e.toRingHom r g) = g := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change e.symm (e ((g.val : Mat F r) i j)) = (g.val : Mat F r) i j
  exact e.symm_apply_apply _

def elementaryEquiv (e : F ≃+* K) (r : ℕ) :
    elementaryRootGroup F r ≃* elementaryRootGroup K r :=
  MulEquiv.ofBijective (scalarElementaryHom e.toRingHom r)
    ⟨(show Function.LeftInverse (scalarElementaryHom e.symm.toRingHom r)
        (scalarElementaryHom e.toRingHom r) from scalar_inverse e r).injective,
      fun h => ⟨scalarElementaryHom e.symm.toRingHom r h, scalar_inverse e.symm r h⟩⟩

def projectiveEquiv (e : F ≃+* K) (r : ℕ) :
    elementaryProjective F r ≃* elementaryProjective K r :=
  CFSGCenterQuotientEquiv.equiv (elementaryEquiv e r)

end SymmetricSubgroupAsymptotics.CFSGOrthogonalBElementaryFieldEquivalence
