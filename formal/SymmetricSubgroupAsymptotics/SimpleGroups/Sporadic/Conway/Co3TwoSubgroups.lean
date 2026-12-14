import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.Co3TwoGroupsRelations
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.TwoGroupClosureTools
import SymmetricSubgroupAsymptotics.SimpleGroups.Sporadic.Conway.DihedralPowerTools
set_option autoImplicit false
noncomputable section
namespace SymmetricSubgroupAsymptotics.Co3TwoSubgroups
open Co3TwoGroupsRelations
abbrev a : G := gen 0
abbrev b : G := gen 1
abbrev c : G := gen 2
abbrev d : G := gen 3
abbrev e : G := gen 4
abbrev f : G := gen 5
abbrev g : G := gen 6
@[expose] def egen : Fin 3 → G := ![b,d,g]
@[expose] def E : Set G := Set.range egen
@[expose] def sgen : Fin 3 → G := ![a,e,c*f]
@[expose] def S : Set G := Set.range sgen
@[expose] def U : Subgroup G := Subgroup.closure E
@[expose] def V : Subgroup G := Subgroup.zpowers c ⊔ Subgroup.closure S

private theorem inv_of_square (x : G) (hx : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hx)

private theorem commute_nonedge (i j : Fin 7) (hij : (i,j) ∈ nonedges) :
    Commute (gen i) (gen j) := by
  have hi := inv_of_square (gen i) (squares i)
  have hj := inv_of_square (gen j) (squares j)
  have hp := inv_of_square (gen i * gen j) (nonedge_square i j hij)
  change gen i * gen j = gen j * gen i
  calc
    gen i * gen j = (gen i * gen j)⁻¹ := hp.symm
    _ = (gen j)⁻¹ * (gen i)⁻¹ := mul_inv_rev _ _
    _ = gen j * gen i := by rw [hi, hj]

private theorem af : Commute a f :=
  DihedralPowerTools.commute_left a g f 3 (squares 0) (squares 6) f_eq (squares 5)
private theorem bg : Commute b g :=
  DihedralPowerTools.commute_left b f g 3 (squares 1) (squares 5) g_eq (squares 6)
private theorem ef : Commute e f := by
  have hf : f = (a*g)^3 := f_eq
  rw [hf]
  exact ((commute_nonedge 0 4 (by decide)).symm.mul_right
    (commute_nonedge 4 6 (by decide))).pow_right 3

private theorem comm_E : E.Pairwise Commute := by
  have hbd := commute_nonedge 1 3 (by decide)
  have hdg := commute_nonedge 3 6 (by decide)
  have hbg := bg
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
  fin_cases i <;> fin_cases j <;> simp_all [egen, Commute, SemiconjBy]

private theorem pow_E : ∀ x ∈ E, x ^ (2 ^ 1) = 1 := by
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · simpa [egen] using squares 1
  · simpa [egen] using squares 3
  · simpa [egen] using squares 6

theorem U_two : IsPGroup 2 U := TwoGroupClosureTools.commuting_closure E 1 comm_E pow_E

private theorem comm_S : S.Pairwise Commute := by
  have hae := commute_nonedge 0 4 (by decide)
  have hacf : Commute a (c*f) := (commute_nonedge 0 2 (by decide)).mul_right af
  have hecf : Commute e (c*f) := (commute_nonedge 2 4 (by decide)).symm.mul_right ef
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
  fin_cases i <;> fin_cases j <;> simp_all [sgen, Commute, SemiconjBy]

private theorem pow_S (hcf : (c*f)^4 = 1) : ∀ x ∈ S, x ^ (2 ^ 2) = 1 := by
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · change (gen 0) ^ (2*2) = 1
    rw [pow_mul,squares 0,one_pow]
  · change (gen 4) ^ (2*2) = 1
    rw [pow_mul,squares 4,one_pow]
  · simpa [sgen] using hcf

private theorem conj_S : ∀ x ∈ S, c*x*c⁻¹ ∈ Subgroup.closure S := by
  have ha : a ∈ Subgroup.closure S := Subgroup.subset_closure ⟨0,rfl⟩
  have he : e ∈ Subgroup.closure S := Subgroup.subset_closure ⟨1,rfl⟩
  have hr : c*f ∈ Subgroup.closure S := Subgroup.subset_closure ⟨2,rfl⟩
  have hca := (commute_nonedge 0 2 (by decide)).symm
  have hce := commute_nonedge 2 4 (by decide)
  have hci := inv_of_square c (squares 2)
  have hfi := inv_of_square f (squares 5)
  have hcc : c*c=1 := by simpa [pow_two] using squares 2
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · change c*a*c⁻¹ ∈ Subgroup.closure S
    simpa [hca.eq,mul_assoc] using ha
  · change c*e*c⁻¹ ∈ Subgroup.closure S
    simpa [hce.eq,mul_assoc] using he
  · change c*(c*f)*c⁻¹ ∈ Subgroup.closure S
    simpa [mul_inv_rev,hfi,hci,←mul_assoc,hcc] using
      (Subgroup.closure S).inv_mem hr

/-- The only extra relation awaiting its original packed kernel check is explicitly retained. -/
theorem V_two [Finite G] (hcf : (c*f)^4 = 1) : IsPGroup 2 V :=
  TwoGroupClosureTools.extend_by_involution c S 2 (squares 2) comm_S (pow_S hcf) conj_S

theorem sup_eq_top : U ⊔ V = ⊤ := by
  have hSV : Subgroup.closure S ≤ V := le_sup_right
  have hcV : Subgroup.zpowers c ≤ V := le_sup_left
  have hUL : U ≤ U ⊔ V := le_sup_left
  have hVR : V ≤ U ⊔ V := le_sup_right
  have hb : b ∈ U := Subgroup.subset_closure ⟨0,rfl⟩
  have hd : d ∈ U := Subgroup.subset_closure ⟨1,rfl⟩
  have hg : g ∈ U := Subgroup.subset_closure ⟨2,rfl⟩
  have ha : a ∈ V := hSV (Subgroup.subset_closure ⟨0,rfl⟩)
  have he : e ∈ V := hSV (Subgroup.subset_closure ⟨1,rfl⟩)
  have hc : c ∈ V := hcV (Subgroup.mem_zpowers c)
  have hr : c*f ∈ V := hSV (Subgroup.subset_closure ⟨2,rfl⟩)
  have hf : f ∈ V := by
    have h := V.mul_mem hc hr
    simpa [←mul_assoc,←pow_two,squares 2] using h
  apply top_unique
  rw [←generates]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact hVR ha
  · exact hUL hb
  · exact hVR hc
  · exact hUL hd
  · exact hVR he
  · exact hVR hf
  · exact hUL hg
end SymmetricSubgroupAsymptotics.Co3TwoSubgroups
