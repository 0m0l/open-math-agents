import OMAStatements.S_arxiv_2101_01296
import Mathlib

open Filter OMA.S_arxiv_2101_01296

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01296.main := by
  intro M A hA hM1 hM2
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have h2 : (1:ℝ) ≤ (2:ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hlow : 3 * Real.pi ^ 2 ≤ M := by
    have : 0 ≤ 3 * Real.pi ^ 2 := by positivity
    nlinarith
  have hsq : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpi.le (by norm_num)]
    norm_num
  have hsqrt : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hup : M < 16 * Real.pi := by
    rw [hsq] at hM2
    nlinarith
  set p := M / (8 * Real.pi) - 1 with hp
  have hp0 : 0 < p := by
    rw [hp, sub_pos, lt_div_iff₀ (by positivity)]
    nlinarith
  have hp1 : p < 1 := by
    rw [hp, sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith
  have hfun : prefactor M A = fun r => A * r ^ p := by
    funext r; rfl
  rw [hfun]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have := (Real.strictMonoOn_rpow_Ici_of_exponent_pos hp0)
      (Set.mem_Ici.2 (le_of_lt hx)) (Set.mem_Ici.2 (le_of_lt hy)) hxy
    exact mul_lt_mul_of_pos_left this hA
  · have hc := (Real.strictConcaveOn_rpow hp0 hp1).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
    refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have := hc.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    nlinarith
  · exact (tendsto_rpow_atTop hp0).const_mul_atTop hA
