module

public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3NaturalA4AlignedLocal
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3DegreeSixAlignedLocal
public import SymmetricSubgroupAsymptotics.Nonbinary.SmallC.C3DegreeTwelveAlignedLocal

@[expose] public section

/-!
# The four remaining aligned numerical consumers

The aligned branch refinement has six intrinsic alternatives.  The ternary
p-group and prime-base alternatives are closed separately.  The remaining
four are the natural-`A4` packet, the degree-six odd-index-two owner, the
degree-six cyclic binary-module owner, and the degree-twelve binary-nine
owner.  Each receives a nonnegative exponentially decaying local row on the
exact aligned canonical family:

* natural `A4`: the family is empty, with coefficient zero;
* degree six: the degree-six row, uniformly over both owners;
* binary nine: the mixed degree-twelve row, using the retained source
  pattern.

The degree-six quotients use the Kovács--Praeger abelianization bound as an
explicit hypothesis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped Classical

namespace SymmetricSubgroupAsymptotics

/-- The four remaining intrinsic alternatives of the aligned owner
refinement. -/
def C3HighAlignedRemainingRefinement {w : ℕ} (k : C3PhysicalOwnerKind)
    (U : Subgroup (Equiv.Perm (Fin w))) : Prop :=
  match k with
  | .ternaryPGroup => False
  | .naturalA4 => IsNaturalA4Action U (Fin w)
  | .degreeSix =>
      Nonempty (C1OddIndexTwoOwnerWitness U) ∨
      Nonempty (C1CyclicBinaryModuleOwnerWitness U)
  | .degreeTwelve => IsC1BinaryNineTopOwner U (Fin w)

/-- An aligned cell whose intrinsic owner is one of the four remaining
consumers. -/
def RemainingAlignedConsumer (j : C3HighAlignedFirstOwnerIndex) : Prop :=
  C3HighAlignedRemainingRefinement (c3PhysicalOwnerKindEquiv j.1.2.1)
    (c3HighAlignedFirstOwnerAction j)

/-- A nonnegative exponentially decaying local row on one aligned cell. -/
def C3HighAlignedLocalRow (j : C3HighAlignedFirstOwnerIndex) : Prop :=
  ∃ g : ℕ → ℝ, (∀ b, 0 ≤ g b) ∧
    (∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ᶠ b : ℕ in atTop, g b ≤ C * (2 : ℝ) ^ (-κ * (b : ℝ))) ∧
    ∀ (n : ℕ) (hn : c3HighAlignedFirstOwnerWidth j ≤ n),
      (Nat.card (FusionWidthCanonicalFamily
        (c3HighAlignedFirstOwnerAction j) hn
        (c3HighAlignedFirstOwnerPredicate j
          (n - c3HighAlignedFirstOwnerWidth j))) : ℝ) /
          exactBenchmark n ≤
        g (n - c3HighAlignedFirstOwnerWidth j) *
          ordinarySubgroupRatio (n - c3HighAlignedFirstOwnerWidth j)

/-- Every earlier numerical row with a nonnegative constant is a local row. -/
theorem C3HighAlignedLocalRow.of_kernel (j : C3HighAlignedFirstOwnerIndex)
    (r : C1EarlierRow) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ (n : ℕ) (hn : c3HighAlignedFirstOwnerWidth j ≤ n),
      (Nat.card (FusionWidthCanonicalFamily
        (c3HighAlignedFirstOwnerAction j) hn
        (c3HighAlignedFirstOwnerPredicate j
          (n - c3HighAlignedFirstOwnerWidth j))) : ℝ) /
          exactBenchmark n ≤
        c1EarlierKernel (n - c3HighAlignedFirstOwnerWidth j) r D
            (Nat.card (Subgroup.normalizer
              (c3HighAlignedFirstOwnerAction j :
                Set (Equiv.Perm (Fin (c3HighAlignedFirstOwnerWidth j))))) : ℝ) *
          ordinarySubgroupRatio (n - c3HighAlignedFirstOwnerWidth j)) :
    C3HighAlignedLocalRow j := by
  have ha : (0 : ℝ) < (Nat.card (Subgroup.normalizer
      (c3HighAlignedFirstOwnerAction j :
        Set (Equiv.Perm (Fin (c3HighAlignedFirstOwnerWidth j))))) : ℝ) := by
    exact_mod_cast Nat.card_pos
  obtain ⟨C, hC, hev⟩ := c1EarlierKernel_eventually r hD ha
  exact ⟨fun b => c1EarlierKernel b r D _, fun b => c1EarlierKernel_nonneg b r hD ha,
    ⟨C, 1 / 36, hC, by norm_num, hev⟩, h⟩

/-- The natural-`A4` aligned cell has the zero local row. -/
theorem c3HighAligned_naturalA4_localRow (j : C3HighAlignedFirstOwnerIndex)
    (hkind : c3PhysicalOwnerKindEquiv j.1.2.1 = C3PhysicalOwnerKind.naturalA4) :
    C3HighAlignedLocalRow j :=
  ⟨fun _ => 0, fun _ => le_rfl,
    ⟨1, 1, one_pos, one_pos, Filter.Eventually.of_forall fun b => by
      show (0 : ℝ) ≤ 1 * (2 : ℝ) ^ (-1 * (b : ℝ))
      positivity⟩,
    fun n hn => c3HighAligned_naturalA4_local_bound j hkind n hn⟩

end SymmetricSubgroupAsymptotics

end
