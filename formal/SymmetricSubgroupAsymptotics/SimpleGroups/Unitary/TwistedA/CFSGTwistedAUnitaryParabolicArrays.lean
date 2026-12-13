module

public import SymmetricSubgroupAsymptotics.SimpleGroups.Unitary.TwistedA.CFSGTwistedAUnitaryUpperMiddleArrays

@[expose] public section

/-! Literal parabolic block equations. A form-isometry fixing the first
basis vector has the exact final covector, so it has the actual
upper/radical/middle block shape. These statements require no triangular
hypothesis on the middle block and no named-group recognition. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix

namespace SymmetricSubgroupAsymptotics.CFSGTwistedAUnitaryUpperArrays
variable {K J : Type*} [CommRing K] [Fintype J] [DecidableEq J]

theorem isometry_first_column_last_row (f : K →+* K) (eps : K)
    (H : Matrix J J K) (M : Matrix (Index J) (Index J) K)
    (hM : (M.map f).transpose * blockForm eps H * M = blockForm eps H)
    (hcol : ∀ i, M i (.inl ()) = if i = .inl () then 1 else 0) :
    ∀ j, M (.inr (.inr ())) j = if j = .inr (.inr ()) then 1 else 0 := by
  intro j
  have he := congrArg (fun A : Matrix (Index J) (Index J) K => A (.inl ()) j) hM
  rcases j with u | (j | u)
  all_goals try cases u
  all_goals simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Fintype.sum_sum_type, hcol, blockForm] using he

theorem parabolic_block_shape (M : Matrix (Index J) (Index J) K)
    (hcol : ∀ i, M i (.inl ()) = if i = .inl () then 1 else 0)
    (hrow : ∀ j, M (.inr (.inr ())) j = if j = .inr (.inr ()) then 1 else 0) :
    M = upperMiddleArray (fun j => M (.inl ()) (.inr (.inl j)))
      (fun i j => M (.inr (.inl i)) (.inr (.inl j)))
      (fun i => M (.inr (.inl i)) (.inr (.inr ()))) (M (.inl ()) (.inr (.inr ()))) := by
  have hc0 : M (.inl ()) (.inl ()) = 1 := by simpa using hcol (.inl ())
  have hci (i : J) : M (.inr (.inl i)) (.inl ()) = 0 := by
    simpa using hcol (.inr (.inl i))
  have hr0 : M (.inr (.inr ())) (.inl ()) = 0 := by simpa using hrow (.inl ())
  have hri (j : J) : M (.inr (.inr ())) (.inr (.inl j)) = 0 := by
    simpa using hrow (.inr (.inl j))
  have hrl : M (.inr (.inr ())) (.inr (.inr ())) = 1 := by
    simpa using hrow (.inr (.inr ()))
  ext (u | (i | u)) (v | (j | v)) <;>
    simp [upperMiddleArray, hc0, hci, hr0, hri, hrl]

theorem upperMiddleArray_det (w v : J → K) (b : K) (A : Matrix J J K) :
    (upperMiddleArray w A v b).det = A.det := by
  let U : Matrix Unit (J ⊕ Unit) K :=
    fun _ j => match j with | .inl k => w k | .inr _ => b
  let V : Matrix J Unit K := fun i _ => v i
  have he : upperMiddleArray w A v b =
      Matrix.fromBlocks (1 : Matrix Unit Unit K) U 0
        (Matrix.fromBlocks A V 0 (1 : Matrix Unit Unit K)) := by
    ext (u | (i | u)) (z | (j | z)) <;>
      simp [upperMiddleArray, Matrix.fromBlocks, U, V]
  have ho := Matrix.det_fromBlocks_zero₂₁ (1 : Matrix Unit Unit K) U
    (Matrix.fromBlocks A V 0 (1 : Matrix Unit Unit K))
  have hi := Matrix.det_fromBlocks_zero₂₁ A V (1 : Matrix Unit Unit K)
  calc
    (upperMiddleArray w A v b).det =
        (Matrix.fromBlocks (1 : Matrix Unit Unit K) U 0
          (Matrix.fromBlocks A V 0 (1 : Matrix Unit Unit K))).det := congrArg Matrix.det he
    _ = (1 : Matrix Unit Unit K).det *
        (Matrix.fromBlocks A V 0 (1 : Matrix Unit Unit K)).det := ho
    _ = A.det := by rw [hi]; simp

end SymmetricSubgroupAsymptotics.CFSGTwistedAUnitaryUpperArrays
