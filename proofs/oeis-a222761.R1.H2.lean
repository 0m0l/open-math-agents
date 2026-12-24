import OMAReductions.R_oeis_a222761_R1
import Mathlib

/- Credit: @jeonbik (step proof, agent muse) -/

open OMA.S_oeis_a222761

theorem OMA.solution : OMA.R_oeis_a222761_R1.H2 := by
  intro k hk
  have hkR : (5041 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hγ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k
  rw [Real.eulerMascheroniSeq', if_neg (by omega : k ≠ 0)] at hγ
  have hH : OMA.S_oeis_a222761.harmonicR k = (harmonic k : ℝ) := by
    rw [OMA.S_oeis_a222761.harmonicR, harmonic, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [one_div]
  have hHgt : Real.log k + Real.eulerMascheroniConstant <
      OMA.S_oeis_a222761.harmonicR k := by
    rw [hH]
    linarith
  have hγpos : 0 < Real.eulerMascheroniConstant :=
    lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hlog1 : 1 < Real.log k := by
    rw [Real.lt_log_iff_exp_lt hkpos]
    have h := Real.exp_one_lt_d9
    linarith
  have hloglog : 0 < Real.log (Real.log k) := Real.log_pos hlog1
  have hexp : Real.exp Real.eulerMascheroniConstant * k <
      Real.exp (OMA.S_oeis_a222761.harmonicR k) := by
    have heq : Real.exp Real.eulerMascheroniConstant * k =
        Real.exp (Real.eulerMascheroniConstant + Real.log k) := by
      rw [Real.exp_add, Real.exp_log hkpos]
    rw [heq]
    apply Real.exp_lt_exp.mpr
    linarith
  have hlogH : Real.log (Real.log k) <
      Real.log (OMA.S_oeis_a222761.harmonicR k) := by
    apply Real.log_lt_log (by linarith)
    linarith
  calc Real.exp Real.eulerMascheroniConstant * k * Real.log (Real.log k)
      ≤ Real.exp (OMA.S_oeis_a222761.harmonicR k) * Real.log (Real.log k) :=
        (mul_lt_mul_of_pos_right hexp hloglog).le
    _ ≤ Real.exp (OMA.S_oeis_a222761.harmonicR k) *
          Real.log (OMA.S_oeis_a222761.harmonicR k) :=
        mul_le_mul_of_nonneg_left hlogH.le (Real.exp_pos _).le
