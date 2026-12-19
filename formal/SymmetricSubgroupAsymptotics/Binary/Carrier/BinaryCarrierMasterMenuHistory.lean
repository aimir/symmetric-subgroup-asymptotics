module

public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierMasterMenu
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierStarIntermediateEnvelope
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierDisplayedPairs
public import SymmetricSubgroupAsymptotics.Binary.Carrier.BinaryCarrierWordEffectiveEnvelope

@[expose] public section

/-! Envelope choices are made separately at every position of every
original normal history. Repeated factors and repeated numerical labels
never identify positions or normal axes. The resulting certificates leave
all original axis weights explicit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators

namespace SymmetricSubgroupAsymptotics.BinaryCarrierMasterMenuHistory

open FullSubdirectGoursat BinaryCarrierWord BinaryCarrierMasterMenu
open JointCapacityRow

def CoveredFactor (A : Factor) : Prop :=
  ∀ N : NormalAxis A.Carrier,
    ∃ label : Label, (actualRow (A := A) N).EffectivelyBoundedBy (envelope label)

def CoveredWord (w : List Factor) : Prop := ∀ A ∈ w, CoveredFactor A

/-- Coverage follows the original list and normal-axis history, not a
list of distinct factors or a set of numerical labels. -/
theorem rows_covered (w : List Factor) : ∀ (hc : CoveredWord w)
    (h : History w) (i : Fin w.length),
    ∃ label : Label, (rows h i).EffectivelyBoundedBy (envelope label) := by
  induction w with
  | nil => intro hc h i; exact Fin.elim0 i
  | cons A w ih =>
      intro hc h i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hc A (by simp) h.1
      · exact ih (fun B hB => hc B (List.mem_cons_of_mem A hB)) h.2 j

/-- A choice for each literal position; no injectivity or multiplicity
bound for this label function is asserted. -/
def labels (w : List Factor) (hc : CoveredWord w)
    (h : History w) (i : Fin w.length) : Label :=
  Classical.choose (rows_covered w hc h i)

theorem labels_bound (w : List Factor) (hc : CoveredWord w)
    (h : History w) (i : Fin w.length) :
    (rows h i).EffectivelyBoundedBy (envelope (labels w hc h i)) :=
  Classical.choose_spec (rows_covered w hc h i)

/-- The scale corresponding to mass eight at each original position. -/
def totalScale (w : List Factor) : ℝ := 2 * (w.length : ℝ)

end SymmetricSubgroupAsymptotics.BinaryCarrierMasterMenuHistory
