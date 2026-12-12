import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovProofSeedA
import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovProofSeedB
import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovProofStage2
import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovProofStage3
import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovProofStage4
import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovProofStage5
import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovProofStage6
import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovProofStage7
import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovProofStage8
import SymmetricSubgroupAsymptotics.CoTwoSelectedKrylovProofRightInverse

set_option maxRecDepth 4096
open scoped Matrix
namespace SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
theorem step1 : m8 *ᵥ c0 = c1 := by
  ext i; fin_cases i <;> decide +kernel
theorem step2 : m8 *ᵥ c1 = c2 := by
  ext i; fin_cases i <;> decide +kernel
theorem step3 : m8 *ᵥ c2 = c3 := by
  ext i; fin_cases i <;> decide +kernel
theorem step4 : m8 *ᵥ c3 = c4 := by
  ext i; fin_cases i <;> decide +kernel
theorem step5 : m8 *ᵥ c4 = c5 := by
  ext i; fin_cases i <;> decide +kernel
theorem step6 : m8 *ᵥ c5 = c6 := by
  ext i; fin_cases i <;> decide +kernel
theorem step7 : m8 *ᵥ c6 = c7 := by
  ext i; fin_cases i <;> decide +kernel
theorem step8 : m8 *ᵥ c7 = c8 := by
  ext i; fin_cases i <;> decide +kernel
theorem step9 : m8 *ᵥ c8 = c9 := by
  ext i; fin_cases i <;> decide +kernel
theorem step10 : m8 *ᵥ c9 = c10 := by
  ext i; fin_cases i <;> decide +kernel
theorem step11 : m8 *ᵥ c10 = c11 := by
  ext i; fin_cases i <;> decide +kernel
theorem step12 : m8 *ᵥ c11 = c12 := by
  ext i; fin_cases i <;> decide +kernel
theorem step13 : m8 *ᵥ c12 = c13 := by
  ext i; fin_cases i <;> decide +kernel
theorem step14 : m8 *ᵥ c13 = c14 := by
  ext i; fin_cases i <;> decide +kernel
theorem step15 : m8 *ᵥ c14 = c15 := by
  ext i; fin_cases i <;> decide +kernel
theorem step16 : m8 *ᵥ c15 = c16 := by
  ext i; fin_cases i <;> decide +kernel
theorem step17 : m8 *ᵥ c16 = c17 := by
  ext i; fin_cases i <;> decide +kernel
theorem step18 : m8 *ᵥ c17 = c18 := by
  ext i; fin_cases i <;> decide +kernel
theorem step19 : m8 *ᵥ c18 = c19 := by
  ext i; fin_cases i <;> decide +kernel
theorem step20 : m8 *ᵥ c19 = c20 := by
  ext i; fin_cases i <;> decide +kernel
theorem step21 : m8 *ᵥ c20 = c21 := by
  ext i; fin_cases i <;> decide +kernel
theorem c0_eq : c0 = v := rfl
theorem column0 : K.col ⟨0, by decide⟩ = c0 := by
  ext j; fin_cases j <;> decide +kernel
private theorem end_pow_succ_apply (T : Module.End (ZMod 2) V) (n : ℕ) (w : V) :
    (T^(n+1)) w = T ((T^n) w) := by
  rw [pow_succ',Module.End.mul_apply]

theorem power0 : (m8.toLin' ^ 0) v = c0 := by simpa using c0_eq.symm
theorem column1 : K.col ⟨1, by decide⟩ = c1 := by
  ext j; fin_cases j <;> decide +kernel
theorem power1 : (m8.toLin' ^ 1) v = c1 := by
  calc (m8.toLin' ^ 1) v = m8.toLin' ((m8.toLin' ^ 0) v) := by
         exact end_pow_succ_apply m8.toLin' 0 v
       _ = m8.toLin' c0 := congrArg m8.toLin' power0
       _ = c1 := by simpa only [Matrix.toLin'_apply] using step1
theorem column2 : K.col ⟨2, by decide⟩ = c2 := by
  ext j; fin_cases j <;> decide +kernel
theorem power2 : (m8.toLin' ^ 2) v = c2 := by
  calc (m8.toLin' ^ 2) v = m8.toLin' ((m8.toLin' ^ 1) v) := by
         exact end_pow_succ_apply m8.toLin' 1 v
       _ = m8.toLin' c1 := congrArg m8.toLin' power1
       _ = c2 := by simpa only [Matrix.toLin'_apply] using step2
theorem column3 : K.col ⟨3, by decide⟩ = c3 := by
  ext j; fin_cases j <;> decide +kernel
theorem power3 : (m8.toLin' ^ 3) v = c3 := by
  calc (m8.toLin' ^ 3) v = m8.toLin' ((m8.toLin' ^ 2) v) := by
         exact end_pow_succ_apply m8.toLin' 2 v
       _ = m8.toLin' c2 := congrArg m8.toLin' power2
       _ = c3 := by simpa only [Matrix.toLin'_apply] using step3
theorem column4 : K.col ⟨4, by decide⟩ = c4 := by
  ext j; fin_cases j <;> decide +kernel
theorem power4 : (m8.toLin' ^ 4) v = c4 := by
  calc (m8.toLin' ^ 4) v = m8.toLin' ((m8.toLin' ^ 3) v) := by
         exact end_pow_succ_apply m8.toLin' 3 v
       _ = m8.toLin' c3 := congrArg m8.toLin' power3
       _ = c4 := by simpa only [Matrix.toLin'_apply] using step4
theorem column5 : K.col ⟨5, by decide⟩ = c5 := by
  ext j; fin_cases j <;> decide +kernel
theorem power5 : (m8.toLin' ^ 5) v = c5 := by
  calc (m8.toLin' ^ 5) v = m8.toLin' ((m8.toLin' ^ 4) v) := by
         exact end_pow_succ_apply m8.toLin' 4 v
       _ = m8.toLin' c4 := congrArg m8.toLin' power4
       _ = c5 := by simpa only [Matrix.toLin'_apply] using step5
theorem column6 : K.col ⟨6, by decide⟩ = c6 := by
  ext j; fin_cases j <;> decide +kernel
theorem power6 : (m8.toLin' ^ 6) v = c6 := by
  calc (m8.toLin' ^ 6) v = m8.toLin' ((m8.toLin' ^ 5) v) := by
         exact end_pow_succ_apply m8.toLin' 5 v
       _ = m8.toLin' c5 := congrArg m8.toLin' power5
       _ = c6 := by simpa only [Matrix.toLin'_apply] using step6
theorem column7 : K.col ⟨7, by decide⟩ = c7 := by
  ext j; fin_cases j <;> decide +kernel
theorem power7 : (m8.toLin' ^ 7) v = c7 := by
  calc (m8.toLin' ^ 7) v = m8.toLin' ((m8.toLin' ^ 6) v) := by
         exact end_pow_succ_apply m8.toLin' 6 v
       _ = m8.toLin' c6 := congrArg m8.toLin' power6
       _ = c7 := by simpa only [Matrix.toLin'_apply] using step7
theorem column8 : K.col ⟨8, by decide⟩ = c8 := by
  ext j; fin_cases j <;> decide +kernel
theorem power8 : (m8.toLin' ^ 8) v = c8 := by
  calc (m8.toLin' ^ 8) v = m8.toLin' ((m8.toLin' ^ 7) v) := by
         exact end_pow_succ_apply m8.toLin' 7 v
       _ = m8.toLin' c7 := congrArg m8.toLin' power7
       _ = c8 := by simpa only [Matrix.toLin'_apply] using step8
theorem column9 : K.col ⟨9, by decide⟩ = c9 := by
  ext j; fin_cases j <;> decide +kernel
theorem power9 : (m8.toLin' ^ 9) v = c9 := by
  calc (m8.toLin' ^ 9) v = m8.toLin' ((m8.toLin' ^ 8) v) := by
         exact end_pow_succ_apply m8.toLin' 8 v
       _ = m8.toLin' c8 := congrArg m8.toLin' power8
       _ = c9 := by simpa only [Matrix.toLin'_apply] using step9
theorem column10 : K.col ⟨10, by decide⟩ = c10 := by
  ext j; fin_cases j <;> decide +kernel
theorem power10 : (m8.toLin' ^ 10) v = c10 := by
  calc (m8.toLin' ^ 10) v = m8.toLin' ((m8.toLin' ^ 9) v) := by
         exact end_pow_succ_apply m8.toLin' 9 v
       _ = m8.toLin' c9 := congrArg m8.toLin' power9
       _ = c10 := by simpa only [Matrix.toLin'_apply] using step10
theorem column11 : K.col ⟨11, by decide⟩ = c11 := by
  ext j; fin_cases j <;> decide +kernel
theorem power11 : (m8.toLin' ^ 11) v = c11 := by
  calc (m8.toLin' ^ 11) v = m8.toLin' ((m8.toLin' ^ 10) v) := by
         exact end_pow_succ_apply m8.toLin' 10 v
       _ = m8.toLin' c10 := congrArg m8.toLin' power10
       _ = c11 := by simpa only [Matrix.toLin'_apply] using step11
theorem column12 : K.col ⟨12, by decide⟩ = c12 := by
  ext j; fin_cases j <;> decide +kernel
theorem power12 : (m8.toLin' ^ 12) v = c12 := by
  calc (m8.toLin' ^ 12) v = m8.toLin' ((m8.toLin' ^ 11) v) := by
         exact end_pow_succ_apply m8.toLin' 11 v
       _ = m8.toLin' c11 := congrArg m8.toLin' power11
       _ = c12 := by simpa only [Matrix.toLin'_apply] using step12
theorem column13 : K.col ⟨13, by decide⟩ = c13 := by
  ext j; fin_cases j <;> decide +kernel
theorem power13 : (m8.toLin' ^ 13) v = c13 := by
  calc (m8.toLin' ^ 13) v = m8.toLin' ((m8.toLin' ^ 12) v) := by
         exact end_pow_succ_apply m8.toLin' 12 v
       _ = m8.toLin' c12 := congrArg m8.toLin' power12
       _ = c13 := by simpa only [Matrix.toLin'_apply] using step13
theorem column14 : K.col ⟨14, by decide⟩ = c14 := by
  ext j; fin_cases j <;> decide +kernel
theorem power14 : (m8.toLin' ^ 14) v = c14 := by
  calc (m8.toLin' ^ 14) v = m8.toLin' ((m8.toLin' ^ 13) v) := by
         exact end_pow_succ_apply m8.toLin' 13 v
       _ = m8.toLin' c13 := congrArg m8.toLin' power13
       _ = c14 := by simpa only [Matrix.toLin'_apply] using step14
theorem column15 : K.col ⟨15, by decide⟩ = c15 := by
  ext j; fin_cases j <;> decide +kernel
theorem power15 : (m8.toLin' ^ 15) v = c15 := by
  calc (m8.toLin' ^ 15) v = m8.toLin' ((m8.toLin' ^ 14) v) := by
         exact end_pow_succ_apply m8.toLin' 14 v
       _ = m8.toLin' c14 := congrArg m8.toLin' power14
       _ = c15 := by simpa only [Matrix.toLin'_apply] using step15
theorem column16 : K.col ⟨16, by decide⟩ = c16 := by
  ext j; fin_cases j <;> decide +kernel
theorem power16 : (m8.toLin' ^ 16) v = c16 := by
  calc (m8.toLin' ^ 16) v = m8.toLin' ((m8.toLin' ^ 15) v) := by
         exact end_pow_succ_apply m8.toLin' 15 v
       _ = m8.toLin' c15 := congrArg m8.toLin' power15
       _ = c16 := by simpa only [Matrix.toLin'_apply] using step16
theorem column17 : K.col ⟨17, by decide⟩ = c17 := by
  ext j; fin_cases j <;> decide +kernel
theorem power17 : (m8.toLin' ^ 17) v = c17 := by
  calc (m8.toLin' ^ 17) v = m8.toLin' ((m8.toLin' ^ 16) v) := by
         exact end_pow_succ_apply m8.toLin' 16 v
       _ = m8.toLin' c16 := congrArg m8.toLin' power16
       _ = c17 := by simpa only [Matrix.toLin'_apply] using step17
theorem column18 : K.col ⟨18, by decide⟩ = c18 := by
  ext j; fin_cases j <;> decide +kernel
theorem power18 : (m8.toLin' ^ 18) v = c18 := by
  calc (m8.toLin' ^ 18) v = m8.toLin' ((m8.toLin' ^ 17) v) := by
         exact end_pow_succ_apply m8.toLin' 17 v
       _ = m8.toLin' c17 := congrArg m8.toLin' power17
       _ = c18 := by simpa only [Matrix.toLin'_apply] using step18
theorem column19 : K.col ⟨19, by decide⟩ = c19 := by
  ext j; fin_cases j <;> decide +kernel
theorem power19 : (m8.toLin' ^ 19) v = c19 := by
  calc (m8.toLin' ^ 19) v = m8.toLin' ((m8.toLin' ^ 18) v) := by
         exact end_pow_succ_apply m8.toLin' 18 v
       _ = m8.toLin' c18 := congrArg m8.toLin' power18
       _ = c19 := by simpa only [Matrix.toLin'_apply] using step19
theorem column20 : K.col ⟨20, by decide⟩ = c20 := by
  ext j; fin_cases j <;> decide +kernel
theorem power20 : (m8.toLin' ^ 20) v = c20 := by
  calc (m8.toLin' ^ 20) v = m8.toLin' ((m8.toLin' ^ 19) v) := by
         exact end_pow_succ_apply m8.toLin' 19 v
       _ = m8.toLin' c19 := congrArg m8.toLin' power19
       _ = c20 := by simpa only [Matrix.toLin'_apply] using step20
theorem column21 : K.col ⟨21, by decide⟩ = c21 := by
  ext j; fin_cases j <;> decide +kernel
theorem power21 : (m8.toLin' ^ 21) v = c21 := by
  calc (m8.toLin' ^ 21) v = m8.toLin' ((m8.toLin' ^ 20) v) := by
         exact end_pow_succ_apply m8.toLin' 20 v
       _ = m8.toLin' c20 := congrArg m8.toLin' power20
       _ = c21 := by simpa only [Matrix.toLin'_apply] using step21
theorem column_power (j : Fin 22) : K.col j = (m8.toLin' ^ j.val) v := by
  fin_cases j
  · exact column0.trans power0.symm
  · exact column1.trans power1.symm
  · exact column2.trans power2.symm
  · exact column3.trans power3.symm
  · exact column4.trans power4.symm
  · exact column5.trans power5.symm
  · exact column6.trans power6.symm
  · exact column7.trans power7.symm
  · exact column8.trans power8.symm
  · exact column9.trans power9.symm
  · exact column10.trans power10.symm
  · exact column11.trans power11.symm
  · exact column12.trans power12.symm
  · exact column13.trans power13.symm
  · exact column14.trans power14.symm
  · exact column15.trans power15.symm
  · exact column16.trans power16.symm
  · exact column17.trans power17.symm
  · exact column18.trans power18.symm
  · exact column19.trans power19.symm
  · exact column20.trans power20.symm
  · exact column21.trans power21.symm
theorem krylov_eq : CyclicVectorCommutant.krylovMatrix m8.toLin' v = K := by
  ext i j; exact congrFun (column_power j).symm i
theorem left_inverse : L * K = 1 := by
  exact mul_eq_one_symm (a := K) (b := L) right_inverse
theorem krylov_right_inverse : CyclicVectorCommutant.krylovMatrix m8.toLin' v * L = 1 := by
  rw [krylov_eq]; exact right_inverse
end SymmetricSubgroupAsymptotics.CoTwoSelectedKrylov
