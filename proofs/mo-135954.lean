import OMAStatements.S_mo_135954
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135954.main := by
  refine ⟨fun _ y => y, ⟨Real.exp, fun t => Real.hasDerivAt_exp t, ?_⟩,
    ⟨fun n => (2 : ℝ) ^ n, ?_, ?_⟩⟩
  · intro h
    have h0 := h 0
    simp at h0
    have he := Real.exp_one_gt_d9
    linarith
  · intro n
    show (2 : ℝ) ^ (n + 1) - 2 ^ n = 2 ^ n
    ring
  · rintro ⟨y, hy, hyn⟩
    have hc : ∀ t, HasDerivAt (fun t => y t * Real.exp (-t)) 0 t := by
      intro t
      have h1 := (hy t).mul ((hasDerivAt_neg t).exp)
      exact h1.congr_deriv (by
        show y t * Real.exp (-t) + y t * (Real.exp (-t) * -1) = 0
        ring)
    have hconst : ∀ t, y t * Real.exp (-t) = y 0 * Real.exp (-0) := fun t =>
      is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt) (fun t => (hc t).deriv) t 0
    have h1 := hconst 1
    have y0 : y 0 = 1 := by simpa using hyn 0
    have y1 : y 1 = 2 := by simpa using hyn 1
    rw [y0, y1, neg_zero, Real.exp_zero, Real.exp_neg] at h1
    have he := Real.exp_one_gt_d9
    have hpos := Real.exp_pos 1
    field_simp at h1
    linarith
