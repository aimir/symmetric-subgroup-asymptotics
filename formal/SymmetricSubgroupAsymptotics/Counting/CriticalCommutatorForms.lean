module

public import SymmetricSubgroupAsymptotics.Counting.CriticalCanonicalProfiles
public import SymmetricSubgroupAsymptotics.GroupTheory.CanonicalLiftStructure

@[expose] public section

/-!
# Commutators in the critical model groups

The orbit actions of a critical profile are `C_2`, `V_4`, `D_8` and `2^{1+4}_+`. Each is a central
extension of its binary quotient: the commutator of `g` and `h` is `κ(ω(ḡ, h̄))`, where `ḡ` and `h̄`
are the images in the quotient, `ω` is an alternating form, and `κ` maps `F_2` into the center
(`criticalLocal_commutator`). For `C_2` and `V_4` both `ω` and `κ` are trivial. For `D_8` and
`2^{1+4}_+` the form `ω` is nondegenerate, `κ` is injective, and its image is the kernel of the
quotient map. Every element satisfies `g^4 = 1`.

Let `D` be the product of the orbit actions of a profile and `π` its map onto `F_2^r`. The
commutators of the preimage `H` of a subspace `U` span the kernel of `π` unless some nonzero
combination `∑ λ_x ω_x` of the forms of the nonabelian orbits vanishes on `U`
(`criticalKernel_le_commutator`). An element of `H` that commutes with `H` lies in the kernel if
`U` projects onto the quotient of every nonabelian orbit and meets the coordinates of the abelian
orbits only in `0` (`criticalLift_center`). Under these conditions the structure theorem of
`CanonicalLiftStructure` applies to `H` (`criticalLift_isCentralFrattiniTwoGroup`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators commutatorElement
open Module

namespace SymmetricSubgroupAsymptotics

theorem binaryDot_smul_left {m : ℕ} (c : ZMod 2) (b a : Fin m → ZMod 2) :
    binaryDot (c • b) a = c * binaryDot b a := by
  simp [binaryDot, Finset.mul_sum, mul_assoc]

theorem binaryDot_smul_right {m : ℕ} (c : ZMod 2) (b a : Fin m → ZMod 2) :
    binaryDot b (c • a) = c * binaryDot b a := by
  simp [binaryDot, Finset.mul_sum, mul_left_comm]

/-! ### The binary Heisenberg groups -/

namespace BinaryHeisenberg

/-- The commutator form on the quotient coordinates `(a, b)`. -/
def form (m : ℕ) : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
    ((Fin m → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun u v ↦ binaryDot u.2 v.1 + binaryDot v.2 u.1)
    (fun u u' v ↦ by simp only [Prod.fst_add, Prod.snd_add, binaryDot_add_left,
      binaryDot_add_right]; ring)
    (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, binaryDot_smul_left,
      binaryDot_smul_right, smul_eq_mul]; ring)
    (fun u v v' ↦ by simp only [Prod.fst_add, Prod.snd_add, binaryDot_add_left,
      binaryDot_add_right]; ring)
    (fun c u v ↦ by simp only [Prod.smul_fst, Prod.smul_snd, binaryDot_smul_left,
      binaryDot_smul_right, smul_eq_mul]; ring)

theorem form_apply (m : ℕ) (u v : (Fin m → ZMod 2) × (Fin m → ZMod 2)) :
    form m u v = binaryDot u.2 v.1 + binaryDot v.2 u.1 := rfl

theorem form_self (m : ℕ) (u : (Fin m → ZMod 2) × (Fin m → ZMod 2)) : form m u u = 0 := by
  rw [form_apply]
  exact binary_add_self _

theorem form_nondegenerate (m : ℕ) (u : (Fin m → ZMod 2) × (Fin m → ZMod 2))
    (h : ∀ v, form m u v = 0) : u = 0 := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · have := h (0, Pi.single i 1)
    simpa [form_apply] using this
  · have := h (Pi.single i 1, 0)
    simpa [form_apply] using this

/-- Two elements commute up to the central value of the commutator form. -/
theorem mul_eq_central_mul {m : ℕ} (g h : BinaryHeisenberg m) :
    g * h = central m (Multiplicative.ofAdd (form m (g.a, g.b) (h.a, h.b))) * (h * g) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  apply BinaryHeisenberg.ext
  · change g.a + h.a = 0 + (h.a + g.a)
    rw [zero_add, add_comm]
  · change g.b + h.b = 0 + (h.b + g.b)
    rw [zero_add, add_comm]
  · change g.c + h.c + binaryDot g.b h.a =
      (binaryDot g.b h.a + binaryDot h.b g.a) + (h.c + g.c + binaryDot h.b g.a) +
        binaryDot 0 (h.a + g.a)
    rw [binaryDot_zero_left]
    linear_combination (-(binaryDot h.b g.a)) * h2

theorem commutator_eq {m : ℕ} (g h : BinaryHeisenberg m) :
    ⁅g, h⁆ = central m (Multiplicative.ofAdd (form m (g.a, g.b) (h.a, h.b))) := by
  rw [commutatorElement_def, mul_eq_central_mul g h]
  group

theorem pow_four {m : ℕ} (g : BinaryHeisenberg m) : g ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, square g, ← map_pow]
  have : (Multiplicative.ofAdd (binaryDot g.b g.a)) ^ 2 = 1 := by
    rw [pow_two, ← ofAdd_add, binary_add_self, ofAdd_zero]
  rw [this, map_one]

theorem central_eq_one {m : ℕ} {z : Multiplicative (ZMod 2)} (h : central m z = 1) : z = 1 := by
  have hc := congrArg BinaryHeisenberg.c h
  exact Multiplicative.toAdd.injective hc

end BinaryHeisenberg

theorem multiplicative_binary_commutator {k : ℕ} (g h : Multiplicative (Fin k → ZMod 2)) :
    ⁅g, h⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm g h)

theorem multiplicative_binary_pow_four {k : ℕ} (g : Multiplicative (Fin k → ZMod 2)) :
    g ^ 4 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  rw [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  have h4 : ((4 : ℕ) : ZMod 2) = 0 := rfl
  rw [h4, zero_mul]

/-! ### The orbit actions -/

/-- The orbit actions `D_8` and `2^{1+4}_+` are nonabelian, `C_2` and `V_4` abelian. -/
def criticalLocalNonabelian : CriticalActionKind → Bool
  | .c2 => false
  | .v4 => false
  | .d8 => true
  | .e8 => true

/-- The commutator form of an orbit action, on its binary quotient. -/
def criticalLocalForm (i : CriticalActionKind) :
    (Fin (criticalLocalRank i) → ZMod 2) →ₗ[ZMod 2]
      (Fin (criticalLocalRank i) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := by
  cases i
  · exact 0
  · exact 0
  · exact (BinaryHeisenberg.form 1).compl₁₂ d8QuotientChart.symm.toLinearMap
      d8QuotientChart.symm.toLinearMap
  · exact (BinaryHeisenberg.form 2).compl₁₂ e8QuotientChart.symm.toLinearMap
      e8QuotientChart.symm.toLinearMap

/-- The central coordinate of an orbit action, trivial for `C_2` and `V_4`. -/
def criticalLocalCentral (i : CriticalActionKind) :
    Multiplicative (ZMod 2) →* CriticalLocalGroup i := by
  cases i
  · exact 1
  · exact 1
  · exact BinaryHeisenberg.central 1
  · exact BinaryHeisenberg.central 2

theorem criticalLocal_commutator (i : CriticalActionKind) (g h : CriticalLocalGroup i) :
    ⁅g, h⁆ = criticalLocalCentral i (Multiplicative.ofAdd (criticalLocalForm i
      (criticalLocalQuotient i g).toAdd (criticalLocalQuotient i h).toAdd)) := by
  cases i
  · exact multiplicative_binary_commutator (k := 1) g h
  · exact multiplicative_binary_commutator (k := 2) g h
  · show ⁅(g : BinaryHeisenberg 1), h⁆ = BinaryHeisenberg.central 1 (Multiplicative.ofAdd
      (BinaryHeisenberg.form 1 (d8QuotientChart.symm (d8QuotientChart (g.a, g.b)))
        (d8QuotientChart.symm (d8QuotientChart (h.a, h.b)))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact BinaryHeisenberg.commutator_eq g h
  · show ⁅(g : BinaryHeisenberg 2), h⁆ = BinaryHeisenberg.central 2 (Multiplicative.ofAdd
      (BinaryHeisenberg.form 2 (e8QuotientChart.symm (e8QuotientChart (g.a, g.b)))
        (e8QuotientChart.symm (e8QuotientChart (h.a, h.b)))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact BinaryHeisenberg.commutator_eq g h

theorem criticalLocal_pow_four (i : CriticalActionKind) (g : CriticalLocalGroup i) :
    g ^ 4 = 1 := by
  cases i
  · exact multiplicative_binary_pow_four (k := 1) g
  · exact multiplicative_binary_pow_four (k := 2) g
  · exact BinaryHeisenberg.pow_four (m := 1) g
  · exact BinaryHeisenberg.pow_four (m := 2) g

theorem criticalLocal_quotient_eq_one (i : CriticalActionKind) (g : CriticalLocalGroup i)
    (hg : criticalLocalQuotient i g = 1) : ∃ z, g = criticalLocalCentral i z := by
  cases i
  · exact ⟨1, hg⟩
  · exact ⟨1, hg⟩
  · obtain ⟨ha, hb⟩ := (criticalLocalQuotient_d8_eq_one g).mp hg
    refine ⟨Multiplicative.ofAdd (g : BinaryHeisenberg 1).c, ?_⟩
    show (g : BinaryHeisenberg 1) = ⟨0, 0, (g : BinaryHeisenberg 1).c⟩
    exact BinaryHeisenberg.ext ha hb rfl
  · obtain ⟨ha, hb⟩ := (criticalLocalQuotient_e8_eq_one g).mp hg
    refine ⟨Multiplicative.ofAdd (g : BinaryHeisenberg 2).c, ?_⟩
    show (g : BinaryHeisenberg 2) = ⟨0, 0, (g : BinaryHeisenberg 2).c⟩
    exact BinaryHeisenberg.ext ha hb rfl

theorem criticalLocal_quotient_central (i : CriticalActionKind) (z : Multiplicative (ZMod 2)) :
    criticalLocalQuotient i (criticalLocalCentral i z) = 1 := by
  cases i
  · rfl
  · rfl
  · exact (criticalLocalQuotient_d8_eq_one _).mpr ⟨rfl, rfl⟩
  · exact (criticalLocalQuotient_e8_eq_one _).mpr ⟨rfl, rfl⟩

theorem criticalLocalCentral_eq_one {i : CriticalActionKind}
    (hi : criticalLocalNonabelian i = true) {z : Multiplicative (ZMod 2)}
    (h : criticalLocalCentral i z = 1) : z = 1 := by
  cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact BinaryHeisenberg.central_eq_one (m := 1) h
  · exact BinaryHeisenberg.central_eq_one (m := 2) h

theorem criticalLocalCentral_abelian {i : CriticalActionKind}
    (hi : criticalLocalNonabelian i = false) (z : Multiplicative (ZMod 2)) :
    criticalLocalCentral i z = 1 := by
  cases i
  · rfl
  · rfl
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

theorem criticalLocalForm_self (i : CriticalActionKind) (u : Fin (criticalLocalRank i) → ZMod 2) :
    criticalLocalForm i u u = 0 := by
  cases i
  · rfl
  · rfl
  · exact BinaryHeisenberg.form_self 1 _
  · exact BinaryHeisenberg.form_self 2 _

theorem criticalLocalForm_nondegenerate {i : CriticalActionKind}
    (hi : criticalLocalNonabelian i = true) (u : Fin (criticalLocalRank i) → ZMod 2)
    (h : ∀ v, criticalLocalForm i u v = 0) : u = 0 := by
  cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · have h' : d8QuotientChart.symm u = 0 := by
      apply BinaryHeisenberg.form_nondegenerate 1
      intro w
      have := h (d8QuotientChart w)
      rwa [show criticalLocalForm .d8 u (d8QuotientChart w) =
        BinaryHeisenberg.form 1 (d8QuotientChart.symm u)
          (d8QuotientChart.symm (d8QuotientChart w)) from rfl,
        LinearEquiv.symm_apply_apply] at this
    have h2 := d8QuotientChart.apply_symm_apply u
    rw [h', map_zero] at h2
    exact h2.symm
  · have h' : e8QuotientChart.symm u = 0 := by
      apply BinaryHeisenberg.form_nondegenerate 2
      intro w
      have := h (e8QuotientChart w)
      rwa [show criticalLocalForm .e8 u (e8QuotientChart w) =
        BinaryHeisenberg.form 2 (e8QuotientChart.symm u)
          (e8QuotientChart.symm (e8QuotientChart w)) from rfl,
        LinearEquiv.symm_apply_apply] at this
    have h2 := e8QuotientChart.apply_symm_apply u
    rw [h', map_zero] at h2
    exact h2.symm

theorem criticalLocalRank_nonabelian {i : CriticalActionKind}
    (hi : criticalLocalNonabelian i = true) :
    criticalLocalRank i = 2 * (criticalLocalRank i / 2) ∧ 1 ≤ criticalLocalRank i / 2 := by
  cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · decide
  · decide

/-! ### The orbit actions of a profile -/

section Profile

variable (p : CriticalProfile)

/-- The commutator form of an occurrence. -/
def criticalOccurrenceForm (x : CriticalProfileOccurrence p) :
    (Fin (criticalOccurrenceRank p x) → ZMod 2) →ₗ[ZMod 2]
      (Fin (criticalOccurrenceRank p x) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  criticalLocalForm x.1

/-- The central coordinate of an occurrence. -/
def criticalOccurrenceCentral (x : CriticalProfileOccurrence p) :
    Multiplicative (ZMod 2) →* CriticalOccurrenceGroup p x :=
  (criticalLocalEquiv x.1).toMonoidHom.comp (criticalLocalCentral x.1)

theorem criticalOccurrence_commutator (x : CriticalProfileOccurrence p)
    (g h : CriticalOccurrenceGroup p x) :
    ⁅g, h⁆ = criticalOccurrenceCentral p x (Multiplicative.ofAdd (criticalOccurrenceForm p x
      (criticalOccurrenceQuotient p x g).toAdd (criticalOccurrenceQuotient p x h).toAdd)) := by
  have he : ⁅g, h⁆ = criticalLocalEquiv x.1
      ⁅(criticalLocalEquiv x.1).symm g, (criticalLocalEquiv x.1).symm h⁆ := by
    rw [map_commutatorElement, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rw [he, criticalLocal_commutator]
  rfl

theorem criticalOccurrence_pow_four (x : CriticalProfileOccurrence p)
    (g : CriticalOccurrenceGroup p x) : g ^ 4 = 1 := by
  have h := congrArg (criticalLocalEquiv x.1) (criticalLocal_pow_four x.1
    ((criticalLocalEquiv x.1).symm g))
  rwa [map_pow, MulEquiv.apply_symm_apply, map_one] at h

theorem criticalOccurrence_quotient_eq_one (x : CriticalProfileOccurrence p)
    (g : CriticalOccurrenceGroup p x) (hg : criticalOccurrenceQuotient p x g = 1) :
    ∃ z, g = criticalOccurrenceCentral p x z := by
  obtain ⟨z, hz⟩ := criticalLocal_quotient_eq_one x.1 ((criticalLocalEquiv x.1).symm g) hg
  refine ⟨z, ?_⟩
  have := congrArg (criticalLocalEquiv x.1) hz
  rwa [MulEquiv.apply_symm_apply] at this

theorem criticalOccurrence_quotient_central (x : CriticalProfileOccurrence p)
    (z : Multiplicative (ZMod 2)) :
    criticalOccurrenceQuotient p x (criticalOccurrenceCentral p x z) = 1 := by
  change criticalLocalQuotient x.1 ((criticalLocalEquiv x.1).symm
    (criticalLocalEquiv x.1 (criticalLocalCentral x.1 z))) = 1
  rw [MulEquiv.symm_apply_apply]
  exact criticalLocal_quotient_central x.1 z

theorem criticalOccurrenceCentral_eq_one {x : CriticalProfileOccurrence p}
    (hx : criticalLocalNonabelian x.1 = true) {z : Multiplicative (ZMod 2)}
    (h : criticalOccurrenceCentral p x z = 1) : z = 1 := by
  apply criticalLocalCentral_eq_one hx
  have h' : criticalLocalEquiv x.1 (criticalLocalCentral x.1 z) = 1 := h
  rwa [MulEquiv.map_eq_one_iff] at h'

theorem criticalOccurrenceCentral_abelian {x : CriticalProfileOccurrence p}
    (hx : criticalLocalNonabelian x.1 = false) (z : Multiplicative (ZMod 2)) :
    criticalOccurrenceCentral p x z = 1 := by
  change criticalLocalEquiv x.1 (criticalLocalCentral x.1 z) = 1
  rw [criticalLocalCentral_abelian hx, map_one]

/-- The central coordinates of all occurrences. -/
def occurrenceProductCentral :
    Multiplicative (CriticalProfileOccurrence p → ZMod 2) →*
      (∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) where
  toFun c x := criticalOccurrenceCentral p x (Multiplicative.ofAdd (c.toAdd x))
  map_one' := by
    funext x
    change criticalOccurrenceCentral p x (Multiplicative.ofAdd 0) = 1
    rw [ofAdd_zero, map_one]
  map_mul' c d := by
    funext x
    change criticalOccurrenceCentral p x (Multiplicative.ofAdd (c.toAdd x + d.toAdd x)) = _
    rw [ofAdd_add, map_mul]
    rfl

theorem criticalOccurrenceChart_quotient
    (g : ∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x)
    (x : CriticalProfileOccurrence p) :
    criticalOccurrenceChart p (criticalOccurrenceProductQuotient p g).toAdd x =
      (criticalOccurrenceQuotient p x (g x)).toAdd := by
  change criticalOccurrenceChart p ((criticalOccurrenceChart p).symm
    (fun x ↦ (criticalOccurrenceQuotient p x (g x)).toAdd)) x = _
  rw [LinearEquiv.apply_symm_apply]

theorem occurrenceProductQuotient_eq_one_iff
    (g : ∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) :
    criticalOccurrenceProductQuotient p g = 1 ↔ ∀ x, criticalOccurrenceQuotient p x (g x) = 1 := by
  constructor
  · intro h x
    apply Multiplicative.toAdd.injective
    rw [← criticalOccurrenceChart_quotient, h, toAdd_one, map_zero, toAdd_one]
    rfl
  · intro h
    apply Multiplicative.toAdd.injective
    apply (criticalOccurrenceChart p).injective
    funext x
    rw [criticalOccurrenceChart_quotient, h x, toAdd_one, toAdd_one, map_zero]
    rfl

theorem occurrenceProduct_pow_four
    (g : ∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) : g ^ 4 = 1 := by
  funext x
  exact criticalOccurrence_pow_four p x (g x)

theorem occurrenceProductKernel_eq (k : ∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x)
    (hk : k ∈ (criticalOccurrenceProductQuotient p).ker) :
    ∃ c, k = occurrenceProductCentral p c := by
  have h := (occurrenceProductQuotient_eq_one_iff p k).mp hk
  choose z hz using fun x ↦ criticalOccurrence_quotient_eq_one p x (k x) (h x)
  refine ⟨Multiplicative.ofAdd (fun x ↦ (z x).toAdd), ?_⟩
  funext x
  exact hz x

theorem occurrenceProductCentral_mem_ker (c : Multiplicative (CriticalProfileOccurrence p → ZMod 2)) :
    occurrenceProductCentral p c ∈ (criticalOccurrenceProductQuotient p).ker := by
  rw [MonoidHom.mem_ker, occurrenceProductQuotient_eq_one_iff]
  intro x
  exact criticalOccurrence_quotient_central p x _

theorem occurrenceProductCentral_central (c : Multiplicative (CriticalProfileOccurrence p → ZMod 2))
    (g : ∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) :
    occurrenceProductCentral p c * g = g * occurrenceProductCentral p c := by
  funext x
  change criticalOccurrenceCentral p x _ * g x = g x * criticalOccurrenceCentral p x _
  have h := criticalOccurrence_commutator p x (criticalOccurrenceCentral p x
    (Multiplicative.ofAdd (c.toAdd x))) (g x)
  rw [criticalOccurrence_quotient_central, toAdd_one, map_zero, LinearMap.zero_apply, ofAdd_zero,
    map_one, commutatorElement_eq_one_iff_mul_comm] at h
  exact h

theorem occurrenceProductKernel_le_center :
    (criticalOccurrenceProductQuotient p).ker ≤
      Subgroup.center (∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) := by
  intro k hk
  obtain ⟨c, rfl⟩ := occurrenceProductKernel_eq p k hk
  rw [Subgroup.mem_center_iff]
  intro g
  exact (occurrenceProductCentral_central p c g).symm

/-- The commutator in the product of the orbit actions. -/
theorem occurrenceProduct_commutator
    (g h : ∀ x : CriticalProfileOccurrence p, CriticalOccurrenceGroup p x) :
    ⁅g, h⁆ = occurrenceProductCentral p (Multiplicative.ofAdd (fun x ↦ criticalOccurrenceForm p x
      (criticalOccurrenceChart p (criticalOccurrenceProductQuotient p g).toAdd x)
      (criticalOccurrenceChart p (criticalOccurrenceProductQuotient p h).toAdd x))) := by
  simp only [criticalOccurrenceChart_quotient]
  funext x
  change ⁅g x, h x⁆ = _
  rw [criticalOccurrence_commutator]
  rfl

theorem occurrenceProductKernel_ne_bot (hp : p.e8 ≠ 0) :
    (criticalOccurrenceProductQuotient p).ker ≠ ⊥ := by
  intro h
  have hx : criticalLocalNonabelian (⟨.e8, ⟨0, Nat.pos_of_ne_zero hp⟩⟩ :
      CriticalProfileOccurrence p).1 = true := rfl
  set x : CriticalProfileOccurrence p := ⟨.e8, ⟨0, Nat.pos_of_ne_zero hp⟩⟩
  have hmem := occurrenceProductCentral_mem_ker p (Multiplicative.ofAdd (Pi.single x 1))
  rw [h, Subgroup.mem_bot] at hmem
  have hx1 := congrFun hmem x
  change criticalOccurrenceCentral p x (Multiplicative.ofAdd
    ((Pi.single x (1 : ZMod 2) : CriticalProfileOccurrence p → ZMod 2) x)) = 1 at hx1
  rw [Pi.single_eq_same] at hx1
  have := criticalOccurrenceCentral_eq_one p hx hx1
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

theorem occurrenceProductKernel_card :
    Nat.card (criticalOccurrenceProductQuotient p).ker = 2 ^ p.kernelRank := by
  have h := criticalCanonicalLift_card p ⊥
  rw [finrank_bot, add_zero] at h
  rw [← h]
  congr 2

/-! ### The commutator and center criteria -/

/-- The commutators of the preimage of `U` span the kernel unless a nonzero combination of the
forms of the nonabelian occurrences vanishes on `U`. -/
theorem criticalKernel_le_commutator (U : Submodule (ZMod 2) (Fin p.rank → ZMod 2))
    (hU : ∀ c : CriticalProfileOccurrence p → ZMod 2,
      (∀ x, criticalLocalNonabelian x.1 = false → c x = 0) → c ≠ 0 →
      ∃ u ∈ U, ∃ v ∈ U, ∑ x, c x * criticalOccurrenceForm p x
        (criticalOccurrenceChart p u x) (criticalOccurrenceChart p v x) ≠ 0) :
    (criticalOccurrenceProductQuotient p).ker ≤
      ⁅canonicalLift (criticalOccurrenceProductQuotient p) U,
        canonicalLift (criticalOccurrenceProductQuotient p) U⁆ := by
  classical
  set π := criticalOccurrenceProductQuotient p
  set H := canonicalLift π U
  have hπ : Function.Surjective π :=
    productBinaryQuotient_surjective _ _ _ _ (criticalOccurrenceQuotient_surjective p)
  let W : Submodule (ZMod 2) (CriticalProfileOccurrence p → ZMod 2) :=
    { carrier := {c | occurrenceProductCentral p (Multiplicative.ofAdd c) ∈ ⁅H, H⁆}
      add_mem' := fun {c d} hc hd ↦ by
        change occurrenceProductCentral p (Multiplicative.ofAdd (c + d)) ∈ ⁅H, H⁆
        rw [ofAdd_add, map_mul]
        exact Subgroup.mul_mem _ hc hd
      zero_mem' := by
        change occurrenceProductCentral p (Multiplicative.ofAdd 0) ∈ ⁅H, H⁆
        rw [ofAdd_zero, map_one]
        exact Subgroup.one_mem _
      smul_mem' := fun a c hc ↦ by
        have ha : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
        rcases ha a with rfl | rfl
        · change occurrenceProductCentral p (Multiplicative.ofAdd ((0 : ZMod 2) • c)) ∈ ⁅H, H⁆
          rw [zero_smul, ofAdd_zero, map_one]
          exact Subgroup.one_mem _
        · rwa [one_smul] }
  have hW : W = ⊤ := by
    by_contra hne
    obtain ⟨μ, hμ0, hμ⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    have hμy : ∀ y : CriticalProfileOccurrence p → ZMod 2, μ y = ∑ x, y x * μ (Pi.single x 1) := by
      intro y
      have hy : y = ∑ x, y x • (Pi.single x (1 : ZMod 2) : CriticalProfileOccurrence p → ZMod 2) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      simp [map_sum, map_smul]
    set c : CriticalProfileOccurrence p → ZMod 2 := fun x ↦ μ (Pi.single x 1) with hc
    have hcab : ∀ x, criticalLocalNonabelian x.1 = false → c x = 0 := by
      intro x hx
      apply LinearMap.mem_ker.mp
      apply hμ
      change occurrenceProductCentral p (Multiplicative.ofAdd (Pi.single x 1)) ∈ ⁅H, H⁆
      have h1 : occurrenceProductCentral p (Multiplicative.ofAdd (Pi.single x 1)) = 1 := by
        funext y
        change criticalOccurrenceCentral p y (Multiplicative.ofAdd
          ((Pi.single x (1 : ZMod 2) : CriticalProfileOccurrence p → ZMod 2) y)) = 1
        by_cases hxy : y = x
        · subst hxy
          exact criticalOccurrenceCentral_abelian p hx _
        · rw [Pi.single_eq_of_ne hxy, ofAdd_zero, map_one]
      rw [h1]
      exact Subgroup.one_mem _
    have hc0 : c ≠ 0 := by
      intro h0
      apply hμ0
      apply LinearMap.ext
      intro y
      rw [hμy y, LinearMap.zero_apply]
      exact Finset.sum_eq_zero (fun x _ ↦ by rw [show μ (Pi.single x 1) = c x from rfl, h0,
        Pi.zero_apply, mul_zero])
    obtain ⟨u, hu, v, hv, hne⟩ := hU c hcab hc0
    apply hne
    obtain ⟨g, hg⟩ := hπ (Multiplicative.ofAdd u)
    obtain ⟨h, hh⟩ := hπ (Multiplicative.ofAdd v)
    have hgH : g ∈ H := by
      change (π g).toAdd ∈ U
      rw [hg, toAdd_ofAdd]
      exact hu
    have hhH : h ∈ H := by
      change (π h).toAdd ∈ U
      rw [hh, toAdd_ofAdd]
      exact hv
    have hcomm := Subgroup.commutator_mem_commutator hgH hhH
    rw [occurrenceProduct_commutator, hg, hh, toAdd_ofAdd, toAdd_ofAdd] at hcomm
    have hker := LinearMap.mem_ker.mp (hμ hcomm)
    rw [hμy] at hker
    rw [← hker]
    exact Finset.sum_congr rfl (fun x _ ↦ mul_comm _ _)
  intro k hk
  obtain ⟨c, rfl⟩ := occurrenceProductKernel_eq p k hk
  have hc : c.toAdd ∈ W := by
    rw [hW]
    exact Submodule.mem_top
  exact hc

/-- An element of the preimage of `U` that commutes with it lies in the kernel, if `U` projects
onto the quotient of every nonabelian occurrence and meets their common kernel only in `0`. -/
theorem criticalLift_center (U : Submodule (ZMod 2) (Fin p.rank → ZMod 2))
    (hfull : ∀ x, criticalLocalNonabelian x.1 = true →
      ∀ e, ∃ v ∈ U, criticalOccurrenceChart p v x = e)
    (hV : ∀ u ∈ U, (∀ x, criticalLocalNonabelian x.1 = true → criticalOccurrenceChart p u x = 0) →
      u = 0) :
    ∀ z ∈ canonicalLift (criticalOccurrenceProductQuotient p) U,
      (∀ h ∈ canonicalLift (criticalOccurrenceProductQuotient p) U, z * h = h * z) →
        criticalOccurrenceProductQuotient p z = 1 := by
  set π := criticalOccurrenceProductQuotient p
  have hπ : Function.Surjective π :=
    productBinaryQuotient_surjective _ _ _ _ (criticalOccurrenceQuotient_surjective p)
  intro z hz hcomm
  have hu : (π z).toAdd ∈ U := hz
  have h0 := hV _ hu (fun x hx ↦ ?_)
  · exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
  apply criticalLocalForm_nondegenerate hx
  intro e
  obtain ⟨v, hv, hve⟩ := hfull x hx e
  obtain ⟨h, hh⟩ := hπ (Multiplicative.ofAdd v)
  have hhH : h ∈ canonicalLift π U := by
    change (π h).toAdd ∈ U
    rw [hh, toAdd_ofAdd]
    exact hv
  have hc := occurrenceProduct_commutator p z h
  rw [commutatorElement_eq_one_iff_mul_comm.mpr (hcomm h hhH), hh, toAdd_ofAdd] at hc
  have hcx := congrFun hc.symm x
  change criticalOccurrenceCentral p x (Multiplicative.ofAdd (criticalOccurrenceForm p x
    (criticalOccurrenceChart p (π z).toAdd x) (criticalOccurrenceChart p v x))) = 1 at hcx
  have := criticalOccurrenceCentral_eq_one p hx hcx
  rw [hve] at this
  exact congrArg Multiplicative.toAdd this

/-- A full canonical lift projects onto the quotient of every occurrence. -/
theorem canonicalLift_chart_surjective (U : Submodule (ZMod 2) (Fin p.rank → ZMod 2))
    (hF : ∀ x, (canonicalLift (criticalOccurrenceProductQuotient p) U).map
      (Pi.evalMonoidHom (CriticalOccurrenceGroup p) x) = ⊤)
    (x : CriticalProfileOccurrence p) (e : Fin (criticalOccurrenceRank p x) → ZMod 2) :
    ∃ v ∈ U, criticalOccurrenceChart p v x = e := by
  obtain ⟨g, hg⟩ := criticalOccurrenceQuotient_surjective p x (Multiplicative.ofAdd e)
  have hgm : g ∈ (canonicalLift (criticalOccurrenceProductQuotient p) U).map
      (Pi.evalMonoidHom (CriticalOccurrenceGroup p) x) := by
    rw [hF x]
    exact Subgroup.mem_top g
  obtain ⟨k, hk, hkg⟩ := hgm
  refine ⟨(criticalOccurrenceProductQuotient p k).toAdd, hk, ?_⟩
  rw [criticalOccurrenceChart_quotient]
  change (criticalOccurrenceQuotient p x (Pi.evalMonoidHom (CriticalOccurrenceGroup p) x k)).toAdd = e
  rw [hkg, hg, toAdd_ofAdd]

/-- The structure of the canonical model subgroups of a profile with a block of `2^{1+4}_+`. -/
theorem criticalLift_isCentralFrattiniTwoGroup (hp : p.e8 ≠ 0)
    (U : Submodule (ZMod 2) (Fin p.rank → ZMod 2))
    (hF : ∀ x, (canonicalLift (criticalOccurrenceProductQuotient p) U).map
      (Pi.evalMonoidHom (CriticalOccurrenceGroup p) x) = ⊤)
    (hU : ∀ c : CriticalProfileOccurrence p → ZMod 2,
      (∀ x, criticalLocalNonabelian x.1 = false → c x = 0) → c ≠ 0 →
      ∃ u ∈ U, ∃ v ∈ U, ∑ x, c x * criticalOccurrenceForm p x
        (criticalOccurrenceChart p u x) (criticalOccurrenceChart p v x) ≠ 0)
    (hV : ∀ u ∈ U, (∀ x, criticalLocalNonabelian x.1 = true → criticalOccurrenceChart p u x = 0) →
      u = 0) :
    IsCentralFrattiniTwoGroup (canonicalLift (criticalOccurrenceProductQuotient p) U) ∧
      binaryQuotientRank (canonicalLift (criticalOccurrenceProductQuotient p) U) =
        finrank (ZMod 2) U ∧
      Nat.card (Subgroup.center (canonicalLift (criticalOccurrenceProductQuotient p) U)) =
        2 ^ p.kernelRank := by
  have hπ : Function.Surjective (criticalOccurrenceProductQuotient p) :=
    productBinaryQuotient_surjective _ _ _ _ (criticalOccurrenceQuotient_surjective p)
  obtain ⟨h1, h2, h3⟩ := canonicalLift_isCentralFrattiniTwoGroup
    (criticalOccurrenceProductQuotient p) U hπ (occurrenceProductKernel_le_center p)
    (occurrenceProduct_pow_four p) (criticalKernel_le_commutator p U hU)
    (criticalLift_center p U (fun x _ ↦ canonicalLift_chart_surjective p U hF x) hV)
    (occurrenceProductKernel_ne_bot p hp)
  exact ⟨h1, h2, h3.trans (occurrenceProductKernel_card p)⟩

end Profile

end SymmetricSubgroupAsymptotics
