import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import SymmetricSubgroupAsymptotics.External.CFSG.Index

/-! Literal carrier bridges for the cyclic and alternating branches.
Both catalogues use the same prime p and the same alternating degree n,
with exactly the same validity proof types. No rank/degree offset, carrier
recognition, classification theorem, or mathematical assumption is used.
This is a legacy SSA adapter: it imports public upstream declarations
normally and introduces no new-style module/private-body dependency. -/
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.TauCetiCyclicAlternatingOldIndex

def cyclicEquiv (p : ℕ) (hp : p.Prime) :
    TauCeti.CFSGIndex.Group (.cyclic p hp) ≃*
      CFSG.Index.Model (.cyclic p hp) := by
  change Multiplicative (ZMod p) ≃* Multiplicative (ZMod p)
  exact MulEquiv.refl _

def alternatingEquiv (n : ℕ) (hn : 5 ≤ n) :
    TauCeti.CFSGIndex.Group (.alternating n hn) ≃*
      CFSG.Index.Model (.alternating n hn) := by
  change ↥(alternatingGroup (Fin n)) ≃* ↥(alternatingGroup (Fin n))
  exact MulEquiv.refl _

end SymmetricSubgroupAsymptotics.TauCetiCyclicAlternatingOldIndex
