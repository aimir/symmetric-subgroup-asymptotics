import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co1TwoGroupsRelations
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.TwoGroupClosureTools
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Co1TwoGroups
open Co1TwoGroupsRelations
abbrev a : G := gen 0
abbrev b : G := gen 1
abbrev c : G := gen 2
abbrev d : G := gen 3
abbrev e : G := gen 4
abbrev f : G := gen 5
abbrev g : G := gen 6
abbrev h : G := gen 7
@[expose] def egen : Fin 4 → G := ![d,e,g,h]
@[expose] def E : Set G := Set.range egen
@[expose] def S : Set G := {a, c * f}
@[expose] def U : Subgroup G := Subgroup.zpowers b ⊔ Subgroup.closure E
@[expose] def V : Subgroup G := Subgroup.zpowers c ⊔ Subgroup.closure S

private theorem inv_of_square (x : G) (hx : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hx)

theorem commute_of_nonedge (i j : Fin 8) (hij : (i,j) ∈ nonedges) :
    Commute (gen i) (gen j) := by
  have hij2 := nonedge_square i j hij
  have hi := inv_of_square (gen i) (squares i)
  have hj := inv_of_square (gen j) (squares j)
  have hprod := inv_of_square (gen i * gen j) hij2
  change gen i * gen j = gen j * gen i
  calc
    gen i * gen j = (gen i * gen j)⁻¹ := hprod.symm
    _ = (gen j)⁻¹ * (gen i)⁻¹ := mul_inv_rev _ _
    _ = gen j * gen i := by rw [hi, hj]

private theorem hcomm_E : E.Pairwise Commute := by
  have hde := commute_of_nonedge 3 4 (by decide)
  have hdg := commute_of_nonedge 3 6 (by decide)
  have hdh := commute_of_nonedge 3 7 (by decide)
  have heg := commute_of_nonedge 4 6 (by decide)
  have heh := commute_of_nonedge 4 7 (by decide)
  have hgh := commute_of_nonedge 6 7 (by decide)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  fin_cases i <;> fin_cases j <;> simp_all [egen, Commute, SemiconjBy]

private theorem hpow_E : ∀ x ∈ E, x ^ (2 ^ 1) = 1 := by
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · simpa [egen] using squares 3
  · simpa [egen] using squares 4
  · simpa [egen] using squares 6
  · simpa [egen] using squares 7

private theorem b_conj_g : b * g * b⁻¹ = e * g := by
  have hb := inv_of_square b (squares 1)
  have hg : g * g = 1 := by simpa [pow_two] using squares 6
  have he : e = (b * g) ^ 2 := e_eq
  rw [he, hb, pow_two]
  simp only [mul_assoc, hg, mul_one]

private theorem b_conj_h : b * h * b⁻¹ = d * h := by
  have hb := inv_of_square b (squares 1)
  have hh : h * h = 1 := by simpa [pow_two] using squares 7
  have hd : d = (b * h) ^ 2 := d_eq
  rw [hd, hb, pow_two]
  simp only [mul_assoc, hh, mul_one]

private theorem hconj_E : ∀ x ∈ E, b * x * b⁻¹ ∈ Subgroup.closure E := by
  have hd : d ∈ Subgroup.closure E := Subgroup.subset_closure ⟨0, rfl⟩
  have he : e ∈ Subgroup.closure E := Subgroup.subset_closure ⟨1, rfl⟩
  have hg : g ∈ Subgroup.closure E := Subgroup.subset_closure ⟨2, rfl⟩
  have hh : h ∈ Subgroup.closure E := Subgroup.subset_closure ⟨3, rfl⟩
  have hbd := commute_of_nonedge 1 3 (by decide)
  have hbe := commute_of_nonedge 1 4 (by decide)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · simpa [egen, hbd.eq, mul_assoc] using hd
  · simpa [egen, hbe.eq, mul_assoc] using he
  · change b * g * b⁻¹ ∈ Subgroup.closure E
    rw [b_conj_g]
    exact (Subgroup.closure E).mul_mem he hg
  · change b * h * b⁻¹ ∈ Subgroup.closure E
    rw [b_conj_h]
    exact (Subgroup.closure E).mul_mem hd hh

theorem U_two [Finite G] : IsPGroup 2 U :=
  TwoGroupClosureTools.extend_by_involution b E 1 (squares 1) hcomm_E hpow_E hconj_E

private theorem hcomm_S : S.Pairwise Commute := by
  have hac := commute_of_nonedge 0 2 (by decide)
  have haf := commute_of_nonedge 0 5 (by decide)
  have har : Commute a (c * f) := hac.mul_right haf
  intro x hx y hy hne
  simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Commute.refl _
  · exact har
  · exact har.symm
  · exact Commute.refl _

private theorem hpow_S : ∀ x ∈ S, x ^ (2 ^ 2) = 1 := by
  intro x hx
  rcases hx with rfl | hx
  · have ha := squares 0
    simpa only [show (2 ^ 2 : ℕ) = 2 * 2 by decide, pow_mul, ha, one_pow]
  · have hx' : x = c * f := Set.mem_singleton_iff.mp hx
    rw [hx']
    exact cf_four

private theorem hconj_S : ∀ x ∈ S, c * x * c⁻¹ ∈ Subgroup.closure S := by
  have ha : a ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have hr : c * f ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have hac := commute_of_nonedge 0 2 (by decide)
  have hc := inv_of_square c (squares 2)
  have hf := inv_of_square f (squares 5)
  have hcc : c * c = 1 := by simpa [pow_two] using squares 2
  intro x hx
  rcases hx with rfl | hx
  · simpa [hac.symm.eq, mul_assoc] using ha
  · have hx' : x = c * f := Set.mem_singleton_iff.mp hx
    rw [hx', hc]
    simpa [mul_inv_rev, hf, hc, ← mul_assoc, hcc] using (Subgroup.closure S).inv_mem hr

theorem V_two [Finite G] : IsPGroup 2 V :=
  TwoGroupClosureTools.extend_by_involution c S 2 (squares 2) hcomm_S hpow_S hconj_S

theorem sup_eq_top : U ⊔ V = ⊤ := by
  have hEU : Subgroup.closure E ≤ U := le_sup_right
  have hbU : Subgroup.zpowers b ≤ U := le_sup_left
  have hSV : Subgroup.closure S ≤ V := le_sup_right
  have hcV : Subgroup.zpowers c ≤ V := le_sup_left
  have hUL : U ≤ U ⊔ V := le_sup_left
  have hVR : V ≤ U ⊔ V := le_sup_right
  have hd : d ∈ U := hEU (Subgroup.subset_closure ⟨0, rfl⟩)
  have he : e ∈ U := hEU (Subgroup.subset_closure ⟨1, rfl⟩)
  have hg : g ∈ U := hEU (Subgroup.subset_closure ⟨2, rfl⟩)
  have hh : h ∈ U := hEU (Subgroup.subset_closure ⟨3, rfl⟩)
  have hb : b ∈ U := hbU (Subgroup.mem_zpowers b)
  have ha : a ∈ V := hSV (Subgroup.subset_closure (by simp [S]))
  have hc : c ∈ V := hcV (Subgroup.mem_zpowers c)
  have hr : c * f ∈ V := hSV (Subgroup.subset_closure (by simp [S]))
  have hf : f ∈ V := by
    have h := V.mul_mem hc hr
    simpa [← mul_assoc, ← pow_two, squares 2] using h
  apply top_unique
  rw [← generates]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hVR ha
  · exact hUL hb
  · exact hVR hc
  · exact hUL hd
  · exact hUL he
  · exact hVR hf
  · exact hUL hg
  · exact hUL hh
end SymmetricSubgroupAsymptotics.Co1TwoGroups
