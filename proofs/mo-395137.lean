import OMAStatements.S_mo_395137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395137.main := by
  intro u h1 hb hc1 hc2 hneg heq
  have hg1 : deriv (fun x => deriv (fun y => u 1 y) x) 0 = 0 := by
    have hz : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, deriv (fun y => u 1 y) x = 0 := by
      intro x hx
      have hev : (fun y => u 1 y) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using h1 y hy
      rw [hev.deriv_eq]; simp
    have hev2 : (fun x => deriv (fun y => u 1 y) x) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with y hy using hz y hy
    rw [hev2.deriv_eq]; simp
  have hEq : Set.EqOn (fun t : ℝ => Real.exp (2 * deriv (fun s => u s 0) t))
      (fun t => -deriv (fun x => deriv (fun y => u t y) x) 0) (Set.Ioo 0 1) := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
    have := heq t ht 0 h0
    have hp := hneg t ht 0 h0
    simp only
    rw [this, Real.exp_log hp]
  have hcl := hEq.closure (by fun_prop) (by fun_prop : Continuous fun t : ℝ => -deriv (fun x => deriv (fun y => u t y) x) 0)
  rw [closure_Ioo (by norm_num)] at hcl
  have := hcl (show (1 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  simp only [hg1, neg_zero] at this
  exact (Real.exp_pos _).ne' this
