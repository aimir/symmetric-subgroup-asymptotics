module

public import Certificates.Kernel.VecCert.HomBound
import all Certificates.Kernel.VecCert.HomBound

public section
namespace CertificateChecks.KernelVec
open CFSG.KC.Ord CFSG.KS.Ord CFSG.Sporadic.SmallF2 CFSG.Sporadic.Bridge

theorem le_range_of_hom_with_images (D : CFSG.Sporadic.SmallF2.Native.VecData) (P : TauCeti.GroupPresentation)
    {w S T L H CM RM ONE LV HV nb Lg Sfin hA hB : Nat} {RB RW : Nat → Nat}
    {rels : List (List (Nat × Bool))}
    (hc : constsOK 2 w S D.d T L H CM RM ONE LV HV = true) (hnb : nb = D.d * S)
    (hrelsP : P.relatorLetters = rels) (hgen : P.generatorCount = Lg)
    (hroot : rootsOK RB (validM 2 nb L H) 1 (Lg + 1) = true)
    (hinv : invsOK RB (mulR 2 w S D.d T L H CM RM) (validM 2 nb L H) Lg ONE = true)
    (hb : relsBounded rels Lg = true)
    (hr : ∀ r < lenRels rels, relOK RB (mulR 2 w S D.d T L H CM RM) rels Lg ONE r = true ∨
      ∃ s < r, relDupOK rels s r = true)
    (hregs : RegsIn D.d w S nb L H Lg RB Sfin)
    (hA0 : 0 < hA) (hAS : hA < Sfin) (hB0 : 0 < hB) (hBS : hB < Sfin)
    (hRA : RB hA = RW 1) (hRB : RB hB = RW 2)
    (hmA : mA D = ordMat 2 D.d w S (RW 1)) (hmB : mB D = ordMat 2 D.d w S (RW 2)) :
    ∃ φ : P.Group →* GL (Fin D.d) (ZMod 2), J D ≤ φ.range ∧
      ∀ i (hi : i < Lg), (φ (presGen P i) : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) =
        ordMat 2 D.d w S (RB (i + 1)) := by
  obtain ⟨hX, hrel⟩ := rels_sound (hnb := hnb) hc hroot hinv hb hr
  set X : Nat → Matrix (Fin D.d) (Fin D.d) (ZMod 2) := fun r => ordMat 2 D.d w S (RB r) with hXdef
  have hXl : ∀ g < Lg, X (Lg + 1 + g) * X (g + 1) = 1 := fun g hg => mul_eq_one_comm.mp (hX g hg)
  let uX : Nat → GL (Fin D.d) (ZMod 2) := fun g =>
    if hg : g < Lg then ⟨X (g + 1), X (Lg + 1 + g), hX g hg, hXl g hg⟩ else 1
  have huX : ∀ g (hg : g < Lg), (uX g : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) = X (g + 1) := by
    intro g hg
    simp [uX, hg]
  have huXi : ∀ g (hg : g < Lg), ((uX g)⁻¹ : GL (Fin D.d) (ZMod 2)).val = X (Lg + 1 + g) := by
    intro g hg
    simp [uX, hg]
  have hletv : ∀ x : Nat × Bool, x.1 < Lg →
      ((if x.2 then uX x.1 else (uX x.1)⁻¹ : GL (Fin D.d) (ZMod 2)) : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) =
        ordMat 2 D.d w S (letM RB Lg x) := by
    rintro ⟨g, s⟩ hg
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [huXi g hg]
      rfl
    · simp only [↓reduceIte]
      rw [huX g hg]
      rfl
  have hrelP : ∀ v ∈ P.relatorLetters, wordProd uX v = 1 := by
    intro v hv
    rw [hrelsP] at hv
    have hlt := relsBounded_spec hb v hv
    apply Units.ext
    rw [wordProd, Units.val_one, ← hrel v hv, ← Units.coeHom_apply, map_list_prod, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro x hx
    exact hletv x (hlt x hx)
  have hg : ∀ i < Lg, i < P.generatorCount := fun i hi => hgen ▸ hi
  let φ := presHom P uX hrelP
  have hcl : ∀ M ∈ Submonoid.closure (rootSet D.d w S Lg RB),
      ∃ u ∈ φ.range, (u : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) = M := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem M hM =>
      obtain ⟨g, hg0, hg2, rfl⟩ := hM
      rcases Nat.lt_or_ge Lg g with hgl | hgl
      · refine ⟨(uX (g - Lg - 1))⁻¹,
          Subgroup.inv_mem _ ⟨presGen P (g - Lg - 1), presHom_presGen P uX hrelP (hg _ (by omega))⟩, ?_⟩
        rw [huXi _ (by omega)]
        have e : Lg + 1 + (g - Lg - 1) = g := by omega
        rw [e]
      · refine ⟨uX (g - 1), ⟨presGen P (g - 1), presHom_presGen P uX hrelP (hg _ (by omega))⟩, ?_⟩
        rw [huX _ (by omega)]
        have e : g - 1 + 1 = g := by omega
        rw [e]
    | one => exact ⟨1, Subgroup.one_mem _, rfl⟩
    | mul M N _ _ hM hN =>
      obtain ⟨u, hu, rfl⟩ := hM
      obtain ⟨v, hv, rfl⟩ := hN
      exact ⟨u * v, Subgroup.mul_mem _ hu hv, rfl⟩
  have hseed : ∀ (M : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) (r : Nat), 0 < r → r < Sfin →
      M = ordMat 2 D.d w S (RB r) →
      ∀ g : GL (Fin D.d) (ZMod 2),
        g = (if h : M.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero M h else 1) → g ∈ φ.range := by
    intro M r hr0 hrS hM g hgdef
    obtain ⟨u, hu, hval⟩ := hcl _ (hregs r hr0 hrS).2
    have hdet : M.det ≠ 0 := by
      rw [hM, ← hval]
      exact (Matrix.isUnits_det_units u).ne_zero
    have : g = u := by
      rw [hgdef]
      simp only [ne_eq, hdet, not_false_eq_true, ↓reduceDIte]
      apply Units.ext
      rw [hval, ← hM]
      rfl
    rw [this]
    exact hu
  have hJ : J D ≤ φ.range := by
    rw [J, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hseed (mA D) hA hA0 hAS (by rw [hmA, hRA]) _ rfl
    · exact hseed (mB D) hB hB0 hBS (by rw [hmB, hRB]) _ rfl
  refine ⟨φ, hJ, ?_⟩
  intro i hi
  change ((presHom P uX hrelP) (presGen P i) : Matrix (Fin D.d) (Fin D.d) (ZMod 2)) = _
  rw [presHom_presGen P uX hrelP (hg i hi)]
  exact huX i hi

end CertificateChecks.KernelVec
