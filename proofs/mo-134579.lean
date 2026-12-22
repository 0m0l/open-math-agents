import OMAStatements.S_mo_134579
import Mathlib

/-
MathOverflow 134579. Sensitivity of the exponential map to metric perturbations.
https://mathoverflow.net/questions/134579
Statement and original disproof (including the sine perturbation) by @AndrewG179,
https://github.com/lefttosolve2/open-math-agents/pull/170805.
Copyright 2026 Guillaume Baud and the Left to Solve contributors. Apache-2.0.
Shortened by @science-prince. One error estimate controls both regularity and
uniform convergence. Only the first coordinate of the limiting ray is needed.
-/

open OMA.S_mo_134579 Filter Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134579.main) := by
  intro H
  let a (x : ℝ) := 3 + sin x
  let k (n : ℕ) : ℝ := n + 1
  let b (n : ℕ) (x : ℝ) := a x - sin (k n * x) / k n
  have ha (x) : 2 ≤ a x ∧ a x ≤ 4 := by
    dsimp [a]
    constructor <;> linarith [neg_one_le_sin x, sin_le_one x]
  have err (n x) : |a x - b n x| ≤ 1 / k n := by
    have hk : 0 < k n := by unfold k; positivity
    rw [show a x - b n x = sin (k n * x) / k n from sub_sub_cancel _ _, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) hk.le
  have hb (n) : regular (b n) := by
    refine ⟨by unfold b a; fun_prop, fun x => ?_⟩
    have hk : 1 ≤ k n := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have h := abs_le.mp ((err n x).trans (one_div_le_one_div_of_le zero_lt_one hk))
    constructor <;> linarith [ha x]
  have hu : TendstoUniformly (fun n x => (b n x)^2) (fun x => (a x)^2) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
      (show 0 < ε / 9 by positivity)] with n hn x
    rw [Real.dist_eq, sq_sub_sq, abs_mul, mul_comm]
    have h : |a x + b n x| ≤ 9 := by
      rw [abs_le]
      constructor <;> linarith [ha x, (hb n).2 x]
    exact lt_of_le_of_lt (mul_le_mul (err n x) h (abs_nonneg _) (show 0 ≤ 1 / k n by unfold k; positivity))
      ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 9)).mp hn)
  have da : HasDerivAt a 1 0 := by
    simpa only [cos_zero] using (hasDerivAt_sin (0 : ℝ)).const_add (3 : ℝ)
  have db (n) : deriv (b n) 0 = 0 := by
    have hn : k n ≠ 0 := by unfold k; positivity
    change deriv (a - fun x => sin (k n * x) / k n) 0 = 0
    simpa [hn] using (da.sub (((hasDerivAt_sin (k n * 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_mul (k n))).div_const (k n))).deriv
  obtain ⟨U, V, ⟨_, _, _, _, _, hv, E, _⟩, L⟩ := H a b (fun _ _ => 0) (fun _ t => t)
    ⟨by unfold a; fun_prop, fun x => by constructor <;> linarith [ha x]⟩ hb hu (by
      intro n
      have hi : ContDiff ℝ 2 (fun t : ℝ => t) := contDiff_id
      simp [ray, db, contDiff_const, hi, deriv_id'', deriv_const])
  have : U = fun _ => 0 := funext fun t => tendsto_nhds_unique (L t).1 tendsto_const_nhds
  subst U
  specialize E 0
  norm_num [hv, da.deriv, a] at E
