import SymmetricSubgroupAsymptotics.OrderMoments.LargeResidualOrderSecondary
import SymmetricSubgroupAsymptotics.ConjugacyClasses.GrowingQuotientAdditiveClassEstimate

/-!
# The class rows of the large residual sector

The class form of `LargeResidualOrderRows`. The main and tail coefficients, with the factor
`|U|^s`, and the parameters are those of the weighted catalogue. The exceptional scalar of an entry
is its raw exceptional term charged with `|U|^s (b!)^s` over the class benchmark
(`largeResidualClassX`).

Every entry has its class local row (`largeResidual_classLocal_bound`): an ordinary or terminal
entry from its source-summed envelope with the class weight, a `B6`, `Y1`, or `SNS2` entry from the
summed source of its certificate. The main coefficients have a mass bound with no divisor
(`largeResidual_classMainMass`), and the exceptional scalar of every entry outside `SNS2` decays
(`largeResidualOuterClass_exceptional`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace SymmetricSubgroupAsymptotics

open OrderMoments Non2UnipotentPrefixFiniteMenu
open LargeSources.Non2UnipotentPrefixFiniteMenu (preE7LargeResidualOrderFamilyAction)

attribute [local instance] subgroupFinite

theorem classGrowingHotKernel_zero (s b w v : ℕ) (η δ c : ℝ) :
    classGrowingHotKernel s b w v 0 η δ c = 0 := by
  unfold classGrowingHotKernel
  ring

theorem classWidthColdKernel_zero (s b w : ℕ) (α : ℝ) :
    classWidthColdKernel s b w 0 α = 0 := by
  unfold classWidthColdKernel
  ring

theorem card_subgroup_le_width_pow {w : ℕ} (U : Subgroup (Equiv.Perm (Fin w))) :
    (Nat.card U : ℝ) ≤ (w : ℝ) ^ w := by
  simpa using card_pow_le_width_pow U 1

/-- The class local bound of a row with zero main coefficient, from a class summed source bound
with cold tail `T 2^{θ b}` and raw exceptional term `E`. -/
theorem tailOnly_classBound {w b : ℕ} (U : Subgroup (Equiv.Perm (Fin w)))
    (P : Subgroup (U × Equiv.Perm (Fin b)) → Prop) (hP : FusionOrbitNatural U P) (s v : ℕ)
    (T η δ c α θ E : ℝ)
    (hsum : (∑ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J * fusionCompleteSourceSum U P J) ≤
      (∑ J : Subgroup (Equiv.Perm (Fin b)), classTerm s J * (T * (2 : ℝ) ^ (θ * b))) +
        (b.factorial : ℝ) ^ s * E) :
    familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (b + w) ≤
      (classGrowingHotKernel s b w v ((Nat.card U : ℝ) ^ s * 0) η δ c +
        classWidthColdKernel s b w ((Nat.card U : ℝ) ^ s * 0) α * classMomentRatio s b +
        classWidthColdKernel s b w ((Nat.card U : ℝ) ^ s * T) θ * classMomentRatio s b) +
      (Nat.card U : ℝ) ^ s * ((b.factorial : ℝ) ^ s * E) / classBenchmark s (b + w) := by
  have h := fusionPhysical_growingQuotient_additiveTail_summedExceptional_classKernel_bound
    (R := PUnit.{1}) U P hP s (v := 1) (1 : PUnit.{1} →* Equiv.Perm (Fin 1))
    (fun _ _ _ => Subsingleton.elim _ _) 0 T 0 θ 0 0 E le_rfl
    (by simpa only [zero_mul, zero_add] using hsum)
  simp only [mul_zero, classGrowingHotKernel_zero, classWidthColdKernel_zero, zero_mul,
    zero_add] at h ⊢
  exact h

/-- A class local bound in the form of the global engine. -/
theorem largeResidual_classLocal_of_bound {w n : ℕ} (hwn : w ≤ n)
    (U : Subgroup (Equiv.Perm (Fin w))) (P : Subgroup (U × Equiv.Perm (Fin (n - w))) → Prop)
    (s v : ℕ) (D T η δ c α θ X : ℝ)
    (h : familyClassSum s (FusionOrbitFamily U (FusionAcceptedOrbitPredicate U P)) /
        classBenchmark s (n - w + w) ≤
      (classGrowingHotKernel s (n - w) w v D η δ c +
        classWidthColdKernel s (n - w) w D α * classMomentRatio s (n - w) +
        classWidthColdKernel s (n - w) w T θ * classMomentRatio s (n - w)) + X) :
    familyClassSum s (FusionWidthCanonicalFamily U hwn P) / classBenchmark s n ≤
      (classGrowingHotKernel s (n - w) w v D η δ c +
        classWidthColdKernel s (n - w) w D α * classMomentRatio s (n - w) +
        classWidthColdKernel s (n - w) w T θ * classMomentRatio s (n - w)) + X := by
  rw [familyClassSum_widthCanonical]
  rw [Nat.sub_add_cancel hwn] at h
  exact h

/-! ### Terminal rows -/

section TerminalRow

variable {w : ℕ} {U : PreE7NonPairActionClass w}

/-- The raw exceptional term of a terminal row. -/
def terminalRowRaw : PreE7LargeResidualTerminalRow w U → ℕ → ℝ
  | .inl _, _ => 0
  | .inr c, b => c.raw b

theorem terminalRowRaw_nonneg (r : PreE7LargeResidualTerminalRow w U) (b : ℕ) :
    0 ≤ terminalRowRaw r b := by
  rcases r with _ | c
  · exact le_rfl
  · exact c.raw_nonneg b

theorem terminalRowRaw_support (r : PreE7LargeResidualTerminalRow w U) :
    (∀ b, terminalRowRaw r b = 0) ∨ w ≤ 12288 := by
  rcases r with _ | c
  · exact Or.inl fun _ => rfl
  · exact c.raw_support

/-- The class local bound of a terminal row. -/
theorem terminalRow_classBound (r : PreE7LargeResidualTerminalRow w U) (s b : ℕ) :
    familyClassSum s (FusionOrbitFamily (preE7NonPairAction w U)
        (FusionAcceptedOrbitPredicate (preE7NonPairAction w U)
          (preE7NoPairNoC3CertifiedFirstOwnerPredicate preE7LargeResidualOrderFamilyAction w
            (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) b))) /
        classBenchmark s (b + w) ≤
      (classGrowingHotKernel s b w (terminalRowV r)
          ((Nat.card (preE7NonPairAction w U) : ℝ) ^ s * terminalRowD r b)
          (terminalRowEta r) (terminalRowDelta r) (terminalRowCutoff r) +
        classWidthColdKernel s b w
          ((Nat.card (preE7NonPairAction w U) : ℝ) ^ s * terminalRowD r b)
          (terminalRowAlpha r) * classMomentRatio s b +
        classWidthColdKernel s b w
          ((Nat.card (preE7NonPairAction w U) : ℝ) ^ s * terminalRowT r b)
          (terminalRowTheta r) * classMomentRatio s b) +
      (Nat.card (preE7NonPairAction w U) : ℝ) ^ s *
        ((b.factorial : ℝ) ^ s * terminalRowRaw r b) / classBenchmark s (b + w) := by
  rcases r with ⟨howner⟩ | c
  · have hempty := preE7LargeResidualOrder_terminalAccepted_isEmpty U howner.down b
    haveI : IsEmpty (FusionOrbitFamily (preE7NonPairAction w U)
        (FusionAcceptedOrbitPredicate (preE7NonPairAction w U)
          (preE7NoPairNoC3CertifiedFirstOwnerPredicate preE7LargeResidualOrderFamilyAction w
            (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) b))) := by
      refine ⟨fun K => ?_⟩
      obtain ⟨_, ⟨⟨_, ⟨_, ⟨⟨M, hM⟩, rfl⟩⟩⟩, rfl⟩⟩ := K
      exact hempty.false ⟨M, hM⟩
    have h0 : familyClassSum s (FusionOrbitFamily (preE7NonPairAction w U)
        (FusionAcceptedOrbitPredicate (preE7NonPairAction w U)
          (preE7NoPairNoC3CertifiedFirstOwnerPredicate preE7LargeResidualOrderFamilyAction w
            (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) b))) = 0 := by
      unfold familyClassSum
      exact finsum_of_isEmpty _
    rw [h0, zero_div]
    simp only [terminalRowD, terminalRowT, terminalRowRaw, mul_zero, classGrowingHotKernel_zero,
      classWidthColdKernel_zero, zero_mul, add_zero, zero_div, le_refl]
  · have h := fusionPhysical_growingQuotient_additiveTail_summedExceptional_classKernel_bound
      (preE7NonPairAction w U)
      (preE7NoPairNoC3CertifiedFirstOwnerPredicate preE7LargeResidualOrderFamilyAction w
        (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) b)
      (preE7NoPairNoC3CertifiedFirstOwnerPredicate_natural preE7LargeResidualOrderFamilyAction w
        (Fin.last preE7NoPairNoC3EarlierOwnerCount, U) b) s c.action c.action_injective
      (c.D b) (c.T b) c.eta c.theta c.delta c.cutoff (c.raw b) (c.D_nonneg b)
      (c.envelope b _ (classSourceWeight s b))
    rw [← c.alpha_eq] at h
    exact h

/-- The class exceptional scalar of a terminal row decays. -/
noncomputable def terminalRow_classExceptional (r : PreE7LargeResidualTerminalRow w U) (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) :
    ExponentialScalarBound (fun b => (Nat.card (preE7NonPairAction w U) : ℝ) ^ s *
      ((b.factorial : ℝ) ^ s * terminalRowRaw r b) / classBenchmark s (b + w)) :=
  match r with
  | .inl _ => ExponentialScalarBound.ofLe zeroExponentialScalarBound 1 one_pos
      (fun b _ => le_of_eq (by simp [terminalRowRaw]))
  | .inr c => ExponentialScalarBound.classOfRaw (preE7NonPairAction w U) c.raw c.raw_nonneg
      (c.rawExceptional hcoarse) s

end TerminalRow

/-! ### Rows -/

section Rows

variable (lit : PreE7CharacterLiterature) (Residual : PreE7LargeResidualTerminalData)

/-- The raw exceptional term of an entry. -/
def largeResidualRaw (w : ℕ) : PreE7LargeResidualOrderIndex w → ℕ → ℝ
  | .ordinary a => (preE7OrderOwnedPackage a).raw
  | .b6 a => fun b => (preE7B6MenuCertificate lit (preE7B6OwnedMenuIndex a)).normalCount *
      tiltedTail b6RankTailExponent (13 / 50) 16 b
  | .y1 a => fun b => (preE7Y1MenuCertificate lit (preE7Y1OwnedMenuIndex a)).normalCount *
      tiltedTail rankTail51Tilt (51 / 200) 17 b
  | .sns2 m => (preE7Sns2MenuCertificate m).hotTerm
  | .terminal t => terminalRowRaw (Residual w t)

/-- The class exceptional scalar of an entry. -/
def largeResidualClassX (s w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) : ℝ :=
  (Nat.card (preE7LargeResidualOrderAction w j) : ℝ) ^ s *
    ((b.factorial : ℝ) ^ s * largeResidualRaw lit Residual w j b) / classBenchmark s (b + w)

theorem largeResidualRaw_nonneg (w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) :
    0 ≤ largeResidualRaw lit Residual w j b := by
  cases j with
  | ordinary a => exact (preE7OrderOwnedPackage a).raw_nonneg b
  | b6 a =>
      exact mul_nonneg (preE7B6MenuCertificate lit _).normalCount_nonneg
        (tiltedTail_nonneg _ _ _ _)
  | y1 a =>
      exact mul_nonneg (preE7Y1MenuCertificate lit _).normalCount_nonneg
        (tiltedTail_nonneg _ _ _ _)
  | sns2 m => exact (preE7Sns2MenuCertificate m).hotTerm_nonneg b
  | terminal t => exact terminalRowRaw_nonneg (Residual w t) b

theorem largeResidualA_le_width_pow (w : ℕ) (j : PreE7LargeResidualOrderIndex w) :
    largeResidualA w j ≤ (w : ℝ) ^ w := by
  unfold largeResidualA preE7ActionNormalizer
  exact card_subgroup_le_width_pow _

/-! ### Local bound -/

/-- Every entry has its class local row. -/
theorem largeResidual_classLocal_bound (s : ℕ) :
    ClassGrowingAdditiveLocalPhysicalBound s 3
      preE7LargeResidualOrderAction preE7LargeResidualOrderPredicate
      (largeResidualOrderD Residual s) (largeResidualOrderT lit Residual s)
      (largeResidualClassX lit Residual s) (largeResidualV Residual)
      (largeResidualEta Residual) (largeResidualDelta Residual) (largeResidualCutoff Residual)
      (largeResidualAlpha Residual) (largeResidualTheta Residual) := by
  intro n j
  obtain ⟨⟨w, hw⟩, i⟩ := j
  have hwn : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hw).2
  rw [GrowingQuotientCanonicalFamily]
  dsimp only
  cases i with
  | ordinary a =>
      have h := fusionPhysical_growingQuotient_additiveTail_summedExceptional_classKernel_bound
        (preE7LargeResidualOrderAction w (.ordinary a))
        (preE7LargeResidualOrderPredicate w (.ordinary a) (n - w))
        (preE7LargeResidualOrderPredicate_natural w (.ordinary a) (n - w)) s
        (preE7OrderOwnedPackage a).action (preE7OrderOwnedPackage a).action_injective
        ((preE7OrderOwnedPackage a).base.package.certificate.D (n - w))
        ((preE7OrderOwnedPackage a).base.package.certificate.T (n - w))
        (preE7OrderOwnedPackage a).base.package.certificate.eta
        (preE7OrderOwnedPackage a).base.package.certificate.theta
        (preE7OrderOwnedPackage a).base.package.certificate.delta
        (preE7OrderOwnedPackage a).base.package.certificate.cutoff
        ((preE7OrderOwnedPackage a).raw (n - w))
        ((preE7OrderOwnedPackage a).base.package.certificate.D_nonneg (n - w))
        ((preE7OrderOwnedPackage a).envelope (n - w) _
          (preE7LargeResidualOrderPredicate_implies_broad w (.ordinary a) (n - w))
          (classSourceWeight s (n - w)))
      rw [← (preE7OrderOwnedPackage a).base.package.certificate.alpha_eq] at h
      exact largeResidual_classLocal_of_bound hwn _ _ s _ _ _ _ _ _ _ _ _ h
  | b6 a =>
      have h := tailOnly_classBound (preE7LargeResidualOrderAction w (.b6 a))
        (preE7LargeResidualOrderPredicate w (.b6 a) (n - w))
        (preE7LargeResidualOrderPredicate_natural w (.b6 a) (n - w)) s
        (preE7EmptyCellDegree w) _ 0 (preE7EmptyCellDelta w) (preE7EmptyCellCutoff w)
        (preE7EmptyCellAlpha w) _ _
        ((preE7B6MenuCertificate lit (preE7B6OwnedMenuIndex a)).weightedSummed (n - w)
          (classSourceWeight s (n - w)) _)
      exact largeResidual_classLocal_of_bound hwn _ _ s _ _ _ _ _ _ _ _ _ h
  | y1 a =>
      have h := tailOnly_classBound (preE7LargeResidualOrderAction w (.y1 a))
        (preE7LargeResidualOrderPredicate w (.y1 a) (n - w))
        (preE7LargeResidualOrderPredicate_natural w (.y1 a) (n - w)) s
        (preE7EmptyCellDegree w) _ 0 (preE7EmptyCellDelta w) (preE7EmptyCellCutoff w)
        (preE7EmptyCellAlpha w) _ _
        ((preE7Y1MenuCertificate lit (preE7Y1OwnedMenuIndex a)).weightedSummed (n - w)
          (classSourceWeight s (n - w)) _)
      exact largeResidual_classLocal_of_bound hwn _ _ s _ _ _ _ _ _ _ _ _ h
  | sns2 m =>
      have h := tailOnly_classBound (preE7LargeResidualOrderAction w (.sns2 m))
        (preE7LargeResidualOrderPredicate w (.sns2 m) (n - w))
        (preE7LargeResidualOrderPredicate_natural w (.sns2 m) (n - w)) s
        (preE7EmptyCellDegree w) _ 0 (preE7EmptyCellDelta w) (preE7EmptyCellCutoff w)
        (preE7EmptyCellAlpha w) _ _
        ((preE7Sns2MenuCertificate m).weightedSummed (n - w) (classSourceWeight s (n - w)) _)
      exact largeResidual_classLocal_of_bound hwn _ _ s _ _ _ _ _ _ _ _ _ h
  | terminal t =>
      exact largeResidual_classLocal_of_bound hwn _ _ s _ _ _ _ _ _ _ _ _
        (terminalRow_classBound (Residual w t) s (n - w))

/-! ### Main mass -/

/-- The main coefficients have the growing menu mass bound with no divisor. -/
theorem largeResidual_classMainMass (hLMM : LucchiniMenegazzoMorigiTransitiveCountInput)
    (s : ℕ) :
    GrowingMenuMassBound 3 (largeResidualOrderD Residual s) (fun _ _ => (1 : ℝ)) :=
  growingMenuMassBound_classCoefficient 3 (by omega) (largeResidualD Residual) largeResidualA
    (fun w j => (Nat.card (preE7LargeResidualOrderAction w j) : ℝ)) s
    (largeResidualD_nonneg Residual) largeResidualA_pos largeResidualA_le_width_pow
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => card_subgroup_le_width_pow _)
    (growingMenuMassBound_of_subquadraticLinearLogSquared (by omega) _ _
      (largeResidualD_nonneg Residual) largeResidualA_one_le
      (preE7LargeResidualOrderIndex_subquadratic hLMM)
      (subquadraticNumeratorBound_of_rowGrowth 1024 _ (largeResidual_growth Residual)))

/-! ### Exceptional rows outside `SNS2` -/

/-- The class exceptional scalar outside the `SNS2` entries. -/
def largeResidualOuterClassX (s w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) : ℝ :=
  match j with
  | .sns2 _ => 0
  | _ => largeResidualClassX lit Residual s w j b

/-- The class exceptional scalar of the `SNS2` entries. -/
def largeResidualSns2ClassX (s w : ℕ) (j : PreE7LargeResidualOrderIndex w) (b : ℕ) : ℝ :=
  match j with
  | .sns2 _ => largeResidualClassX lit Residual s w j b
  | _ => 0

/-- The class exceptional scalar of an entry outside `SNS2` decays. -/
noncomputable def largeResidualOuterClass_exceptional (s : ℕ)
    (hcoarse : FusionCoarseEstimate (fun n => (subgroupCount n : ℝ))) (w : ℕ)
    (j : PreE7LargeResidualOrderIndex w) :
    ExponentialScalarBound (largeResidualOuterClassX lit Residual s w j) :=
  match j with
  | .ordinary a => ExponentialScalarBound.classOfRaw (preE7NonPairAction w a.2.1)
      (preE7OrderOwnedPackage a).raw (preE7OrderOwnedPackage a).raw_nonneg
      ((preE7OrderOwnedPackage a).rawExceptional hcoarse) s
  | .b6 a => ExponentialScalarBound.classOfRaw (preE7NonPairAction w a.2.1)
      (fun b => (preE7B6MenuCertificate lit (preE7B6OwnedMenuIndex a)).normalCount *
        tiltedTail b6RankTailExponent (13 / 50) 16 b)
      (fun _ => mul_nonneg (preE7B6MenuCertificate lit _).normalCount_nonneg
        (tiltedTail_nonneg _ _ _ _))
      ((preE7B6MenuCertificate lit (preE7B6OwnedMenuIndex a)).rawExceptional hcoarse) s
  | .y1 a => ExponentialScalarBound.classOfRaw (preE7NonPairAction w a.2.1)
      (fun b => (preE7Y1MenuCertificate lit (preE7Y1OwnedMenuIndex a)).normalCount *
        tiltedTail rankTail51Tilt (51 / 200) 17 b)
      (fun _ => mul_nonneg (preE7Y1MenuCertificate lit _).normalCount_nonneg
        (tiltedTail_nonneg _ _ _ _))
      ((preE7Y1MenuCertificate lit (preE7Y1OwnedMenuIndex a)).rawExceptional hcoarse) s
  | .sns2 _ => zeroExponentialScalarBound
  | .terminal t => terminalRow_classExceptional (Residual w t) s hcoarse

theorem largeResidualOuterClass_exceptional_support (s w : ℕ)
    (j : PreE7LargeResidualOrderIndex w) (hw : 12288 < w) :
    largeResidualOuterClassX lit Residual s w j = 0 := by
  cases j with
  | sns2 m => rfl
  | ordinary a =>
      rcases (preE7OrderOwnedPackage a).raw_support with h | h
      · funext b
        simp only [largeResidualOuterClassX, largeResidualClassX, largeResidualRaw, h b, mul_zero,
          zero_div, Pi.zero_apply]
      · omega
  | b6 a =>
      have := preE7B6Menu_width (preE7B6OwnedMenuIndex a)
      omega
  | y1 a =>
      have := preE7Y1Menu_width (preE7Y1OwnedMenuIndex a)
      omega
  | terminal t =>
      rcases terminalRowRaw_support (Residual w t) with h | h
      · funext b
        simp only [largeResidualOuterClassX, largeResidualClassX, largeResidualRaw, h b, mul_zero,
          zero_div, Pi.zero_apply]
      · omega

end Rows

end SymmetricSubgroupAsymptotics

end
