import OMAStatements.S_mo_383938
import Mathlib
-- Credit: @pankajarm

namespace OMA.X214w4A

lemma cos_lt (m n : ℕ) (hm : 3 ≤ m) (hmn : m < n) :
    Real.cos (Real.pi / (m : ℝ)) < Real.cos (Real.pi / (n : ℝ)) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hmpos : (0 : ℝ) < m := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · positivity
  · rw [div_le_iff₀ hmpos]; nlinarith [Real.pi_pos]
  · exact div_lt_div_of_pos_left Real.pi_pos hmpos hn'

lemma cos_pos' (n : ℕ) (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / (n : ℝ)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have : 0 < Real.pi / n := by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_iff₀ hnpos]; nlinarith [Real.pi_pos]

lemma cos_lt_one' (n : ℕ) (hn : 3 ≤ n) : Real.cos (Real.pi / (n : ℝ)) < 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := Real.pi / n) le_rfl
    (by rw [div_le_iff₀ hnpos]; nlinarith [Real.pi_pos]) (by positivity)
  simpa using this

end OMA.X214w4A

open OMA.X214w4A in
theorem OMA.solution : type_of% @OMA.S_mo_383938.main := by
  unfold OMA.S_mo_383938.jonesIndex
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · have : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [this, Real.cos_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · have : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [this, Real.cos_pi_div_six]
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · intro m n hm hmn
    have h1 := cos_lt m n hm hmn
    have h2 := cos_pos' m hm
    have : Real.cos (Real.pi / (m : ℝ)) ^ 2 < Real.cos (Real.pi / (n : ℝ)) ^ 2 := by
      nlinarith
    linarith
  · intro n hn
    have h1 := cos_lt_one' n hn
    have h2 := cos_pos' n hn
    nlinarith
  · have h : Filter.Tendsto (fun n : ℕ => Real.pi / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat Real.pi
    have h2 := ((Real.continuous_cos.tendsto 0).comp h).pow 2
    have h3 := h2.const_mul 4
    simpa using h3
