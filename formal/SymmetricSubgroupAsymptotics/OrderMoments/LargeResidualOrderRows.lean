import SymmetricSubgroupAsymptotics.OrderMoments.LargeResidualOrderCatalogue
import SymmetricSubgroupAsymptotics.OrderMoments.TailOnlyOrderRows
import SymmetricSubgroupAsymptotics.OrderMoments.MenuRowGrowth
import SymmetricSubgroupAsymptotics.OrderMoments.AdditiveExceptionalOrderEngine
import SymmetricSubgroupAsymptotics.Nonbinary.Non2.Non2PreE7RankTailMainNumerics

/-!
# The weighted rows of the large residual sector

The rows of the weighted catalogue `PreE7LargeResidualOrderIndex`. An ordinary entry has the rows
of its weighted package. A `B6`, `Y1`, or `SNS2` entry has no main row, and its tail and
exceptional rows are those of `TailOnlyOrderRows`. A terminal action has a weighted terminal row,
or an owner, in which case it accepts no subgroup.

The main and tail coefficients carry the factor `|U|^s`. The file proves the local bound of every
entry (`largeResidual_local_bound`), the parameter bound, and the mass bound of the main
coefficients (`largeResidual_mainMass`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
open Filter

namespace SymmetricSubgroupAsymptotics.OrderMoments

open Non2UnipotentPrefixFiniteMenu RepeatedMarkerOwnerBound
open LargeSources.Non2UnipotentPrefixFiniteMenu (preE7LargeResidualOrderFamilyAction)

/-! ### Terminal rows -/

/-- The data of a terminal action: an owner, or a weighted terminal row. -/
abbrev PreE7LargeResidualTerminalRow (w : ℕ) (U : PreE7NonPairActionClass w) : Type 1 :=
  PLift (∃ k : Fin preE7NoPairNoC3EarlierOwnerCount,
      preE7LargeResidualOrderFamilyAction (preE7NoPairNoC3EarlierOwnerEquiv k) w U) ⊕
    LargeSources.Non2UnipotentPrefixFiniteMenu.PreE7NumericalRankTailResidualChoice w U

/-- The data of every terminal action of width at least four. -/
abbrev PreE7LargeResidualTerminalData : Type 1 :=
  ∀ w (t : PreE7NumericalTerminalIndex w), PreE7LargeResidualTerminalRow w t.action

section TerminalRow

variable {w : ℕ} {U : PreE7NonPairActionClass w}

def terminalRowD : PreE7LargeResidualTerminalRow w U → ℕ → ℝ
  | .inl _, _ => 0
  | .inr c, b => c.D b

def terminalRowT : PreE7LargeResidualTerminalRow w U → ℕ → ℝ
  | .inl _, _ => 0
  | .inr c, b => c.T b

def terminalRowX : PreE7LargeResidualTerminalRow w U → ℕ → ℕ → ℝ
  | .inl _, _, _ => 0
  | .inr c, s, b => c.X s b

def terminalRowV : PreE7LargeResidualTerminalRow w U → ℕ
  | .inl _ => preE7EmptyCellDegree w
  | .inr c => c.v

def terminalRowEta : PreE7LargeResidualTerminalRow w U → ℝ
  | .inl _ => 0
  | .inr c => c.eta

def terminalRowDelta : PreE7LargeResidualTerminalRow w U → ℝ
  | .inl _ => preE7EmptyCellDelta w
  | .inr c => c.delta

def terminalRowCutoff : PreE7LargeResidualTerminalRow w U → ℝ
  | .inl _ => preE7EmptyCellCutoff w
  | .inr c => c.cutoff

def terminalRowAlpha : PreE7LargeResidualTerminalRow w U → ℝ
  | .inl _ => preE7EmptyCellAlpha w
  | .inr c => c.alpha

def terminalRowTheta : PreE7LargeResidualTerminalRow w U → ℝ
  | .inl _ => 0
  | .inr c => c.theta

theorem terminalRowD_nonneg (r : PreE7LargeResidualTerminalRow w U) (b : ℕ) :
    0 ≤ terminalRowD r b := by
  rcases r with _ | c
  · exact le_rfl
  · exact c.D_nonneg b

theorem terminalRowT_nonneg (r : PreE7LargeResidualTerminalRow w U) (b : ℕ) :
    0 ≤ terminalRowT r b := by
  rcases r with _ | c
  · exact le_rfl
  · exact c.T_nonneg b

theorem terminalRowT_le_D (r : PreE7LargeResidualTerminalRow w U) (b : ℕ) :
    terminalRowT r b ≤ terminalRowD r b := by
  rcases r with _ | c
  · exact le_rfl
  · exact c.T_le_D b

theorem terminalRow_entryParameters (r : PreE7LargeResidualTerminalRow w U) :
    PreE7CharacterEntryParameters preE7CharacterRho w (terminalRowV r) (terminalRowEta r)
      (terminalRowDelta r) (terminalRowCutoff r) (terminalRowAlpha r) (terminalRowTheta r) := by
  rcases r with _ | c
  · exact preE7EmptyCell_entryParameters (preE7NonPairAction_width_three_le U)
  · exact c.parameters

theorem terminalRow_growth (r : PreE7LargeResidualTerminalRow w U) :
    MenuRowGrowth 1024 w (terminalRowD r) := by
  rcases r with _ | c
  · exact menuRowGrowth_zero 1024 w
  · rcases c.main_total_growth with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

def terminalRow_exceptional (r : PreE7LargeResidualTerminalRow w U) (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ExponentialScalarBound (terminalRowX r s) :=
  match r with
  | .inl _ => zeroExponentialScalarBound
  | .inr c => c.exceptional s hcoarse

theorem terminalRow_exceptional_support (r : PreE7LargeResidualTerminalRow w U) (s : ℕ) :
    terminalRowX r s = 0 ∨ w ≤ 12288 := by
  rcases r with _ | c
  · exact Or.inl rfl
  · rcases c.exceptional_support with h | h
    · exact Or.inl (h s)
    · exact Or.inr h

end TerminalRow

/-- With a zero main coefficient the hot and cold kernels vanish. -/
theorem tailOnly_kernel_eq (s b w v : ℕ) (A η δ c α T θ : ℝ) :
    growingQuotientHotKernel (orderMoment s) b w v 0 A η δ c +
        weightedWidthColdKernel s b w 0 A α * orderMomentRatio s b +
        weightedWidthColdKernel s b w T A θ * orderMomentRatio s b =
      weightedWidthColdKernel s b w T A θ * orderMomentRatio s b := by
  have h1 := growingQuotientHotKernel_mul_left (orderMoment s) b w v 0 1 A η δ c
  have h2 := weightedWidthColdKernel_mul_left s b w 0 1 A α
  rw [zero_mul, zero_mul] at h1 h2
  rw [h1, h2]
  ring

theorem zeroRow_kernel_eq (s b w v : ℕ) (A η δ c α θ : ℝ) :
    growingQuotientHotKernel (orderMoment s) b w v 0 A η δ c +
        weightedWidthColdKernel s b w 0 A α * orderMomentRatio s b +
        weightedWidthColdKernel s b w 0 A θ * orderMomentRatio s b = 0 := by
  rw [tailOnly_kernel_eq]
  have h2 := weightedWidthColdKernel_mul_left s b w 0 1 A θ
  rw [zero_mul, zero_mul] at h2
  rw [h2, zero_mul]

/-- The weighted local bound of a terminal row. -/
theorem terminalRow_bound {w : ℕ} {U : PreE7NonPairActionClass w}
    (r : PreE7LargeResidualTerminalRow w U) (s b : ℕ) :
    (∑ᶠ K : FusionOrbitFamily (preE7NonPairAction w U)
        (FusionAcceptedOrbitPredicate (preE7NonPairAction w U)
          (preE7NoPairNoC3CertifiedFirstOwnerPredicate preE7LargeResidualOrderFamilyAction w
            (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) b)), (Nat.card K.1 : ℝ) ^ s) /
        weightedBenchmark s (b + w) ≤
      (Nat.card (preE7NonPairAction w U) : ℝ) ^ s *
        (growingQuotientHotKernel (orderMoment s) b w (terminalRowV r) (terminalRowD r b)
            (preE7ActionNormalizer w U) (terminalRowEta r) (terminalRowDelta r)
            (terminalRowCutoff r) +
          weightedWidthColdKernel s b w (terminalRowD r b) (preE7ActionNormalizer w U)
            (terminalRowAlpha r) * orderMomentRatio s b +
          weightedWidthColdKernel s b w (terminalRowT r b) (preE7ActionNormalizer w U)
            (terminalRowTheta r) * orderMomentRatio s b) +
        terminalRowX r s b := by
  rcases r with ⟨howner⟩ | c
  · have hempty := preE7LargeResidualOrder_terminalAccepted_isEmpty U howner.down b
    haveI : IsEmpty (FusionOrbitFamily (preE7NonPairAction w U)
        (FusionAcceptedOrbitPredicate (preE7NonPairAction w U)
          (preE7NoPairNoC3CertifiedFirstOwnerPredicate preE7LargeResidualOrderFamilyAction w
            (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) b))) := by
      refine ⟨fun K => ?_⟩
      obtain ⟨_, ⟨⟨_, ⟨_, ⟨⟨M, hM⟩, rfl⟩⟩⟩, rfl⟩⟩ := K
      exact hempty.false ⟨M, hM⟩
    rw [finsum_of_isEmpty, zero_div]
    simp only [terminalRowV, terminalRowD, terminalRowT, terminalRowX, terminalRowEta,
      terminalRowDelta, terminalRowCutoff, terminalRowAlpha, terminalRowTheta]
    rw [zeroRow_kernel_eq, mul_zero, add_zero]
  · exact c.order_bound s b _
      (preE7NoPairNoC3CertifiedFirstOwnerPredicate_natural preE7LargeResidualOrderFamilyAction w
        (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) b)
      (fun H hH => ⟨hH.1.1.1, hH.1.2⟩)

/-! ### Rows -/

/-- The weighted package of an ordinary entry. -/
noncomputable def preE7OrderOwnedPackage {w : ℕ} (a : PreE7OrderOwnedIndex w) :
    PreE7EarlierOrderPackage (preE7NoPairNoC3EarlierOwnerEquiv a.1) w a.2.1 :=
  Classical.choice a.2.2

section Rows

variable (lit : PreE7CharacterLiterature) (Residual : PreE7LargeResidualTerminalData)

/-- The main coefficient, without the factor `|U|^s`. -/
def largeResidualD (w : ℕ) : PreE7LargeResidualOrderIndex w → ℕ → ℝ
  | .ordinary a => (preE7OrderOwnedPackage a).base.package.certificate.D
  | .b6 _ | .y1 _ | .sns2 _ => fun _ => 0
  | .terminal t => terminalRowD (Residual w t)

/-- The tail coefficient, without the factor `|U|^s`. -/
def largeResidualT (w : ℕ) : PreE7LargeResidualOrderIndex w → ℕ → ℝ
  | .ordinary a => (preE7OrderOwnedPackage a).base.package.certificate.T
  | .b6 a => preE7B6MenuCoefficient lit (preE7B6OwnedMenuIndex a)
  | .y1 a => preE7Y1MenuCoefficient lit (preE7Y1OwnedMenuIndex a)
  | .sns2 m => preE7Sns2MenuCoefficient m
  | .terminal t => terminalRowT (Residual w t)

/-- The exceptional scalar. -/
def largeResidualX (s w : ℕ) : PreE7LargeResidualOrderIndex w → ℕ → ℝ
  | .ordinary a => (preE7OrderOwnedPackage a).X s
  | .b6 a => (preE7B6MenuCertificate lit (preE7B6OwnedMenuIndex a)).orderExceptional s
  | .y1 a => (preE7Y1MenuCertificate lit (preE7Y1OwnedMenuIndex a)).orderExceptional s
  | .sns2 m => (preE7Sns2MenuCertificate m).orderExceptional s
  | .terminal t => terminalRowX (Residual w t) s

def largeResidualA (w : ℕ) (j : PreE7LargeResidualOrderIndex w) : ℝ :=
  preE7ActionNormalizer w (preE7LargeResidualOrderActionClass j)

def largeResidualV (w : ℕ) : PreE7LargeResidualOrderIndex w → ℕ
  | .ordinary a => (preE7OrderOwnedPackage a).base.package.certificate.v
  | .b6 _ | .y1 _ | .sns2 _ => preE7EmptyCellDegree w
  | .terminal t => terminalRowV (Residual w t)

def largeResidualEta (w : ℕ) : PreE7LargeResidualOrderIndex w → ℝ
  | .ordinary a => (preE7OrderOwnedPackage a).base.package.certificate.eta
  | .b6 _ | .y1 _ | .sns2 _ => 0
  | .terminal t => terminalRowEta (Residual w t)

def largeResidualDelta (w : ℕ) : PreE7LargeResidualOrderIndex w → ℝ
  | .ordinary a => (preE7OrderOwnedPackage a).base.package.certificate.delta
  | .b6 _ | .y1 _ | .sns2 _ => preE7EmptyCellDelta w
  | .terminal t => terminalRowDelta (Residual w t)

def largeResidualCutoff (w : ℕ) : PreE7LargeResidualOrderIndex w → ℝ
  | .ordinary a => (preE7OrderOwnedPackage a).base.package.certificate.cutoff
  | .b6 _ | .y1 _ | .sns2 _ => preE7EmptyCellCutoff w
  | .terminal t => terminalRowCutoff (Residual w t)

def largeResidualAlpha (w : ℕ) : PreE7LargeResidualOrderIndex w → ℝ
  | .ordinary a => (preE7OrderOwnedPackage a).base.package.certificate.alpha
  | .b6 _ | .y1 _ | .sns2 _ => preE7EmptyCellAlpha w
  | .terminal t => terminalRowAlpha (Residual w t)

/-- The slope of the tail row. -/
def largeResidualTheta (w : ℕ) : PreE7LargeResidualOrderIndex w → ℝ
  | .ordinary a => (preE7OrderOwnedPackage a).base.package.certificate.theta
  | .b6 _ => 4 / 3
  | .y1 _ => 153 / 200
  | .sns2 m => preE7Sns2MenuSlope m
  | .terminal t => terminalRowTheta (Residual w t)

/-- The slope of the entry parameters: zero for the `B6`, `Y1`, and `SNS2` entries. -/
def largeResidualParameterTheta (w : ℕ) : PreE7LargeResidualOrderIndex w → ℝ
  | .ordinary a => (preE7OrderOwnedPackage a).base.package.certificate.theta
  | .b6 _ | .y1 _ | .sns2 _ => 0
  | .terminal t => terminalRowTheta (Residual w t)

/-- The weighted main coefficient. -/
def largeResidualOrderD (s w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) : ℝ :=
  (Nat.card (preE7LargeResidualOrderAction w j) : ℝ) ^ s * largeResidualD Residual w j b

/-- The weighted tail coefficient. -/
def largeResidualOrderT (s w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) : ℝ :=
  (Nat.card (preE7LargeResidualOrderAction w j) : ℝ) ^ s * largeResidualT lit Residual w j b

theorem largeResidualD_nonneg (w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) :
    0 ≤ largeResidualD Residual w j b := by
  cases j with
  | ordinary a => exact (preE7OrderOwnedPackage a).base.package.certificate.D_nonneg b
  | b6 | y1 | sns2 => exact le_rfl
  | terminal t => exact terminalRowD_nonneg (Residual w t) b

theorem largeResidualT_nonneg (w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) :
    0 ≤ largeResidualT lit Residual w j b := by
  cases j with
  | ordinary a => exact (preE7OrderOwnedPackage a).base.package.certificate.T_nonneg b
  | b6 a => exact preE7B6MenuCoefficient_nonneg lit _ _
  | y1 a => exact preE7Y1MenuCoefficient_nonneg lit _ _
  | sns2 m => exact preE7Sns2MenuCoefficient_nonneg _ _
  | terminal t => exact terminalRowT_nonneg (Residual w t) b

theorem largeResidualOrderD_nonneg (s w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) :
    0 ≤ largeResidualOrderD Residual s w j b :=
  mul_nonneg (by positivity) (largeResidualD_nonneg Residual w j b)

theorem largeResidualOrderT_nonneg (s w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) :
    0 ≤ largeResidualOrderT lit Residual s w j b :=
  mul_nonneg (by positivity) (largeResidualT_nonneg lit Residual w j b)

theorem largeResidualA_pos (w : ℕ) (j : PreE7LargeResidualOrderIndex w) :
    0 < largeResidualA w j :=
  preE7ActionNormalizer_pos w _

theorem largeResidualA_one_le (w : ℕ) (j : PreE7LargeResidualOrderIndex w) :
    1 ≤ largeResidualA w j := by
  unfold largeResidualA preE7ActionNormalizer
  exact_mod_cast (Nat.card_pos (α := Subgroup.normalizer
    (preE7NonPairAction w (preE7LargeResidualOrderActionClass j) :
      Set (Equiv.Perm (Fin w)))))

/-! ### Local bound -/

/-- A local bound with the factor `|U|^s` outside, in the form of the global engine. -/
theorem largeResidual_local_of_bound {w n : ℕ} (hwn : w ≤ n) (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin (n - w))) → Prop) (s v : ℕ) (D T A η δ c α θ X : ℝ)
    (h : (∑ᶠ K : FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P),
          (Nat.card K.1 : ℝ) ^ s) / weightedBenchmark s (n - w + w) ≤
      (Nat.card U : ℝ) ^ s *
        (growingQuotientHotKernel (orderMoment s) (n - w) w v D A η δ c +
          weightedWidthColdKernel s (n - w) w D A α * orderMomentRatio s (n - w) +
          weightedWidthColdKernel s (n - w) w T A θ * orderMomentRatio s (n - w)) + X) :
    familyOrderSum s (FusionWidthCanonicalFamily U hwn P) / weightedBenchmark s n ≤
      (growingQuotientHotKernel (orderMoment s) (n - w) w v ((Nat.card U : ℝ) ^ s * D) A η δ c +
        weightedWidthColdKernel s (n - w) w ((Nat.card U : ℝ) ^ s * D) A α *
          orderMomentRatio s (n - w) +
        weightedWidthColdKernel s (n - w) w ((Nat.card U : ℝ) ^ s * T) A θ *
          orderMomentRatio s (n - w)) + X := by
  rw [familyOrderSum_widthCanonical]
  rw [Nat.sub_add_cancel hwn] at h
  refine h.trans_eq ?_
  rw [growingQuotientHotKernel_mul_left, weightedWidthColdKernel_mul_left,
    weightedWidthColdKernel_mul_left]
  ring

/-- Every entry has its weighted local row. -/
theorem largeResidual_local_bound (s : ℕ) :
    GrowingQuotientOrderAdditiveLocalPhysicalBound s 3
      preE7LargeResidualOrderAction preE7LargeResidualOrderPredicate
      (largeResidualOrderD Residual s) (largeResidualOrderT lit Residual s)
      (largeResidualX lit Residual s) largeResidualA (largeResidualV Residual)
      (largeResidualEta Residual) (largeResidualDelta Residual) (largeResidualCutoff Residual)
      (largeResidualAlpha Residual) (largeResidualTheta Residual) := by
  intro n j
  obtain ⟨⟨w, hw⟩, i⟩ := j
  have hwn : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hw).2
  rw [GrowingQuotientCanonicalFamily]
  dsimp only
  cases i with
  | ordinary a =>
      have h := (preE7OrderOwnedPackage a).order_bound s (n - w)
        (preE7LargeResidualOrderPredicate w (.ordinary a) (n - w))
        (preE7LargeResidualOrderPredicate_natural w (.ordinary a) (n - w))
        (preE7LargeResidualOrderPredicate_implies_broad w (.ordinary a) (n - w))
      exact largeResidual_local_of_bound hwn _ _ s _ _ _ _ _ _ _ _ _ _ h
  | b6 a =>
      have h := (preE7B6MenuCertificate lit (preE7B6OwnedMenuIndex a)).orderBound s (n - w)
        (preE7LargeResidualOrderPredicate w (.b6 a) (n - w))
        (preE7LargeResidualOrderPredicate_natural w (.b6 a) (n - w))
      rw [← tailOnly_kernel_eq s (n - w) w (preE7EmptyCellDegree w) _ 0 (preE7EmptyCellDelta w)
        (preE7EmptyCellCutoff w) (preE7EmptyCellAlpha w)] at h
      exact largeResidual_local_of_bound hwn _ _ s _ 0 _ _ _ _ _ _ _ _ h
  | y1 a =>
      have h := (preE7Y1MenuCertificate lit (preE7Y1OwnedMenuIndex a)).orderBound s (n - w)
        (preE7LargeResidualOrderPredicate w (.y1 a) (n - w))
        (preE7LargeResidualOrderPredicate_natural w (.y1 a) (n - w))
      rw [← tailOnly_kernel_eq s (n - w) w (preE7EmptyCellDegree w) _ 0 (preE7EmptyCellDelta w)
        (preE7EmptyCellCutoff w) (preE7EmptyCellAlpha w)] at h
      exact largeResidual_local_of_bound hwn _ _ s _ 0 _ _ _ _ _ _ _ _ h
  | sns2 m =>
      have h := (preE7Sns2MenuCertificate m).orderBound s (n - w)
        (preE7LargeResidualOrderPredicate w (.sns2 m) (n - w))
        (preE7LargeResidualOrderPredicate_natural w (.sns2 m) (n - w))
      rw [← tailOnly_kernel_eq s (n - w) w (preE7EmptyCellDegree w) _ 0 (preE7EmptyCellDelta w)
        (preE7EmptyCellCutoff w) (preE7EmptyCellAlpha w)] at h
      exact largeResidual_local_of_bound hwn _ _ s _ 0 _ _ _ _ _ _ _ _ h
  | terminal t =>
      exact largeResidual_local_of_bound hwn _ _ s _ _ _ _ _ _ _ _ _ _
        (terminalRow_bound (Residual w t) s (n - w))

/-! ### Parameters -/

theorem largeResidual_entryParameters (w : ℕ) (j : PreE7LargeResidualOrderIndex w) :
    PreE7CharacterEntryParameters preE7CharacterRho w
      (largeResidualV Residual w j) (largeResidualEta Residual w j)
      (largeResidualDelta Residual w j) (largeResidualCutoff Residual w j)
      (largeResidualAlpha Residual w j) (largeResidualParameterTheta Residual w j) := by
  cases j with
  | ordinary a => exact (preE7OrderOwnedPackage a).base.parameters
  | b6 a => exact preE7EmptyCell_entryParameters (preE7NonPairAction_width_three_le a.2.1)
  | y1 a => exact preE7EmptyCell_entryParameters (preE7NonPairAction_width_three_le a.2.1)
  | sns2 m => exact preE7EmptyCell_entryParameters (preE7NonPairAction_width_three_le m.1)
  | terminal t => exact terminalRow_entryParameters (Residual w t)

theorem largeResidual_parameterBound :
    GrowingQuotientParameterBound preE7CharacterRho (largeResidualV Residual)
      (largeResidualEta Residual) (largeResidualDelta Residual)
      (largeResidualCutoff Residual) (largeResidualAlpha Residual) :=
  (growingQuotientParameterBound_of_entryParameters
    (largeResidual_entryParameters Residual)).1

/-! ### Main mass -/

theorem largeResidual_growth (w : ℕ) (j : PreE7LargeResidualOrderIndex w) :
    MenuRowGrowth 1024 w (largeResidualD Residual w j) := by
  cases j with
  | ordinary a => exact (preE7OrderOwnedPackage a).base.main_total_growth
  | b6 | y1 | sns2 => exact menuRowGrowth_zero 1024 w
  | terminal t => exact terminalRow_growth (Residual w t)

end Rows

/-- The weighted catalogue as a sum of its five kinds of entries. -/
noncomputable def preE7LargeResidualOrderIndexEquiv (w : ℕ) :
    PreE7LargeResidualOrderIndex w ≃
      PreE7OrderOwnedIndex w ⊕ (PreE7B6OwnedIndex w ⊕ (PreE7Y1OwnedIndex w ⊕
        (PreE7Sns2MenuIndex w ⊕ PreE7NumericalTerminalIndex w))) where
  toFun
    | .ordinary a => .inl a
    | .b6 a => .inr (.inl a)
    | .y1 a => .inr (.inr (.inl a))
    | .sns2 a => .inr (.inr (.inr (.inl a)))
    | .terminal t => .inr (.inr (.inr (.inr t)))
  invFun
    | .inl a => .ordinary a
    | .inr (.inl a) => .b6 a
    | .inr (.inr (.inl a)) => .y1 a
    | .inr (.inr (.inr (.inl a))) => .sns2 a
    | .inr (.inr (.inr (.inr t))) => .terminal t
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    intro x
    rcases x with a | a
    · rfl
    · rcases a with a | a
      · rfl
      · rcases a with a | a
        · rfl
        · rcases a with a | a <;> rfl

private theorem ownerActionIndex_card_le (w : ℕ)
    (F : Fin preE7NoPairNoC3EarlierOwnerCount → PreE7NonPairActionClass w → Prop) :
    Nat.card (Σ k : Fin preE7NoPairNoC3EarlierOwnerCount,
      {U : PreE7NonPairActionClass w // F k U}) ≤
      preE7NoPairNoC3EarlierOwnerCount * Nat.card (PreE7NonPairActionClass w) := by
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Fin preE7NoPairNoC3EarlierOwnerCount, Nat.card (PreE7NonPairActionClass w) :=
      Finset.sum_le_sum (fun _ _ => Finite.card_subtype_le _)
    _ = _ := by simp

/-- The number of entries of width `w` is subquadratic in `w`. -/
theorem preE7LargeResidualOrderIndex_subquadratic
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput) :
    SubquadraticMenuIndexCount PreE7LargeResidualOrderIndex := by
  intro epsilon hepsilon
  obtain ⟨B, hB, hcount⟩ := hLMM epsilon hepsilon
  let tags : ℕ := 3 * preE7NoPairNoC3EarlierOwnerCount + 2
  refine ⟨(tags : ℝ) * B, mul_nonneg (Nat.cast_nonneg _) hB, ?_⟩
  intro w
  let M := preE7NoPairNoC3EarlierOwnerCount * Nat.card (PreE7NonPairActionClass w)
  have hord : Nat.card (PreE7OrderOwnedIndex w) ≤ M :=
    ownerActionIndex_card_le w
      (fun k U => Nonempty (PreE7EarlierOrderPackage (preE7NoPairNoC3EarlierOwnerEquiv k) w U))
  have hb6 : Nat.card (PreE7B6OwnedIndex w) ≤ M :=
    ownerActionIndex_card_le w
      (fun k U => preE7NoPairNoC3EarlierOwnerEquiv k = .b6 ∧ Nonempty (PreE7B6SourceData w U))
  have hy1 : Nat.card (PreE7Y1OwnedIndex w) ≤ M :=
    ownerActionIndex_card_le w
      (fun k U => preE7NoPairNoC3EarlierOwnerEquiv k = .y1 ∧ Nonempty (PreE7Y1SourceData w U))
  have hsns2 : Nat.card (PreE7Sns2MenuIndex w) ≤ Nat.card (PreE7NonPairActionClass w) :=
    Finite.card_subtype_le _
  have hterminal : Nat.card (PreE7NumericalTerminalIndex w) ≤
      Nat.card (PreE7NonPairActionClass w) :=
    Nat.card_le_card_of_injective
      (fun t : PreE7NumericalTerminalIndex w => t.action) (by
        intro a b h
        cases a
        cases b
        simp_all only [PreE7NumericalTerminalIndex.mk.injEq])
  have heq : Nat.card (PreE7LargeResidualOrderIndex w) =
      Nat.card (PreE7OrderOwnedIndex w) + (Nat.card (PreE7B6OwnedIndex w) +
        (Nat.card (PreE7Y1OwnedIndex w) + (Nat.card (PreE7Sns2MenuIndex w) +
          Nat.card (PreE7NumericalTerminalIndex w)))) := by
    rw [Nat.card_congr (preE7LargeResidualOrderIndexEquiv w)]
    simp only [Nat.card_sum]
  have hcard : Nat.card (PreE7LargeResidualOrderIndex w) ≤
      tags * Nat.card (PreE7NonPairActionClass w) := by
    rw [heq]
    calc
      _ ≤ M + (M + (M + (Nat.card (PreE7NonPairActionClass w) +
          Nat.card (PreE7NonPairActionClass w)))) :=
        Nat.add_le_add hord (Nat.add_le_add hb6 (Nat.add_le_add hy1
          (Nat.add_le_add hsns2 hterminal)))
      _ = tags * Nat.card (PreE7NonPairActionClass w) := by
        dsimp only [M, tags]
        ring
  have haction := (preE7NonPairActionClass_card_le_preE7 w).trans
    (preE7ActionClass_card_le_labelled w)
  calc
    (Nat.card (PreE7LargeResidualOrderIndex w) : ℝ) ≤
        (tags : ℝ) * (Nat.card (PreE7NonPairActionClass w) : ℝ) := by
      exact_mod_cast hcard
    _ ≤ (tags : ℝ) * (Nat.card (LabelledTransitiveSubgroup w) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast haction) (Nat.cast_nonneg _)
    _ ≤ (tags : ℝ) * (B * (2 : ℝ) ^ (epsilon * (w : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hcount w) (Nat.cast_nonneg _)
    _ = ((tags : ℝ) * B) * (2 : ℝ) ^ (epsilon * (w : ℝ) ^ 2) := by ring

/-- The weighted main coefficients have the growing menu mass bound. -/
theorem largeResidual_mainMass (Residual : PreE7LargeResidualTerminalData)
    (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput) (s : ℕ) :
    GrowingMenuMassBound 3 (largeResidualOrderD Residual s) largeResidualA :=
  growingMenuMassBound_pow_card (by omega) preE7LargeResidualOrderAction
    (largeResidualD Residual) largeResidualA s (largeResidualD_nonneg Residual)
    largeResidualA_pos
    (growingMenuMassBound_of_subquadraticLinearLogSquared (by omega) _ _
      (largeResidualD_nonneg Residual) largeResidualA_one_le
      (preE7LargeResidualOrderIndex_subquadratic hLMM)
      (subquadraticNumeratorBound_of_rowGrowth 1024 _ (largeResidual_growth Residual)))

end SymmetricSubgroupAsymptotics.OrderMoments

end
