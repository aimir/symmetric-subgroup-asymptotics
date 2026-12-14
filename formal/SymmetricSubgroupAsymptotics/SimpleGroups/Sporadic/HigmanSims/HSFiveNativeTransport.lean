module

public import CFSG.RankThree.Native.HSMcLSmall
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Solvable

/-! The transport of the HS normalizer row from the 100-point model `hs100P` to AxiomMath's native
HS along `hs100Equiv`. In a plain file, and in a module file when transported along
`hs100Equiv.symm` directly, Lean 4.35 times out evaluating the native HS seed matrices while it
matches the two multiplications; the pattern of AxiomMath's `HSFiveLocal` (a variable carrier `K`
with `θ : K ≃* hs100P`) elaborates at once. A module file cannot
import plain files, so the property is restated here as `Body`, the second conjunct of
`SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime`, and the two transport lemmas are
copied verbatim from `SolubleSylowNormalizerPrime` and `CFSGGoodSylowPrime`. -/

public section

namespace SymmetricSubgroupAsymptotics.HSFiveNativeTransport

/-- The second conjunct of `SolubleSylowNormalizerGeneration.SolubleSylowNormalizerPrime`. -/
@[expose] def Body (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∃ (P : Sylow p G) (g : G),
    IsSolvable (Subgroup.normalizer (P : Set G)) ∧
      Subgroup.closure (((Subgroup.normalizer (P : Set G)) : Set G) ∪
        (Subgroup.normalizer (P : Set G)).map (MulAut.conj g).toMonoidHom) = ⊤

/-- Copy of `SolubleSylowNormalizerGeneration.two_conjugates_generate_map`. -/
theorem two_conjugates_generate_map {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (P : Subgroup G) (g : G)
    (hgen : Subgroup.closure ((P : Set G) ∪ P.map (MulAut.conj g).toMonoidHom) = ⊤) :
    Subgroup.closure (((P.map e.toMonoidHom) : Set H) ∪
      (P.map e.toMonoidHom).map (MulAut.conj (e g)).toMonoidHom) = ⊤ := by
  let K := Subgroup.closure (((P.map e.toMonoidHom) : Set H) ∪
    (P.map e.toMonoidHom).map (MulAut.conj (e g)).toMonoidHom)
  have hP : P ≤ K.comap e.toMonoidHom := by
    intro x hx
    exact Subgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩)
  have hC : P.map (MulAut.conj g).toMonoidHom ≤ K.comap e.toMonoidHom := by
    rintro _ ⟨x, hx, rfl⟩
    change e (g * x * g⁻¹) ∈ K
    rw [e.map_mul, e.map_mul, e.map_inv]
    exact Subgroup.subset_closure (Or.inr ⟨e x, ⟨x, hx, rfl⟩, rfl⟩)
  have hle := (Subgroup.closure_le (K.comap e.toMonoidHom)).mpr (Set.union_subset hP hC)
  rw [hgen] at hle
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := e.surjective y
  exact hle (Subgroup.mem_top x)

/-- Copy of `SolubleSylowNormalizerGeneration.map`, for `Body`. -/
theorem map_body {G H : Type*} [Group G] [Group H] [Finite G]
    (e : G ≃* H) {p : ℕ} (hprime : p.Prime) (hp : Body G p) : Body H p := by
  obtain ⟨P, g, hsol, hgen⟩ := hp
  letI : Fact p.Prime := ⟨hprime⟩
  let Q : Sylow p H := P.mapSurjective (f := e.toMonoidHom) e.surjective
  let N := Subgroup.normalizer (P : Set G)
  have hN : N.map e.toMonoidHom = Subgroup.normalizer (Q : Set H) :=
    Subgroup.map_equiv_normalizer_eq (P : Subgroup G) e
  refine ⟨Q, e g, ?_, ?_⟩
  · letI : IsSolvable N := hsol
    let a := N.equivMapOfInjective e.toMonoidHom e.injective
    have hm : IsSolvable (N.map e.toMonoidHom) :=
      @Group.isSolvable_of_isSolvable_injective _ _ _ _
        a.symm.toMonoidHom a.symm.injective hsol
    rw [hN] at hm
    exact hm
  · have hm := two_conjugates_generate_map e N g hgen
    rw [hN] at hm
    exact hm

/-- As in AxiomMath's `HSFiveLocal`, the carrier is a variable `K` and only `θ : K ≃* hs100P` is
used; transporting along `hs100Equiv.symm` directly times out even in a module file. -/
theorem of_hs100_equiv {K : Type*} [Group K] (θ : K ≃* CFSG.RankThree.Native.hs100P)
    (h : Body CFSG.RankThree.Native.hs100P 5) : Body K 5 :=
  map_body (G := CFSG.RankThree.Native.hs100P) (H := K) θ.symm Nat.prime_five h

theorem native_of_hs100 (h : Body CFSG.RankThree.Native.hs100P 5) :
    Body CFSG.Blueprint.NativeSporadic.HS 5 :=
  of_hs100_equiv (K := CFSG.Blueprint.NativeSporadic.HS) CFSG.RankThree.Native.hs100Equiv h

/-- Back along an equivalence `G ≃* H`; generic, for the plain-file application to the native HS
(as `ActualSporadicNumericalTransport.outer_card_le_two` is applied in
`HigmanSimsActualNumericalPayload`). -/
theorem comap_body {G H : Type*} [Group G] [Group H] [Finite H] (e : G ≃* H) {p : ℕ}
    (hprime : p.Prime) (hp : Body H p) : Body G p :=
  map_body e.symm hprime hp

end SymmetricSubgroupAsymptotics.HSFiveNativeTransport
