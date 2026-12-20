import OMAStatements.S_mo_184228
import Mathlib

open OMA.S_mo_184228 in
theorem OMA.solution : type_of% @OMA.S_mo_184228.main := by
  have hc : ∀ t x y : ℝ, 0 < t → cost t x y = (x-y)^2 + t * Real.log (2*Real.pi*t) := by
    intro t x y ht
    have hp : 0 < 2 * Real.pi * t := by positivity
    simp only [cost, heat]
    rw [Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.2 hp).ne', Real.log_exp, Real.log_sqrt hp.le]
    field_simp
    ring
  refine ⟨hc, fun t ht C => ?_⟩
  set K := t * Real.log (2*Real.pi*t)
  obtain ⟨n, hn⟩ := exists_nat_gt (|K| + |C|)
  refine ⟨0, n, 2*n, ?_⟩
  rw [hc t _ _ ht, hc t _ _ ht, hc t _ _ ht]
  have h1 : (1 : ℝ) ≤ n := by
    have : (0:ℝ) ≤ |K| + |C| := by positivity
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast this.ne')
  nlinarith [abs_nonneg K, abs_nonneg C, le_abs_self K, le_abs_self C, neg_abs_le K, neg_abs_le C]
