import OMAStatements.S_mo_480136
import Mathlib

open Real Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480136.main) := by
  intro claim
  let h (t : ℝ) := t - sin t * cos t
  let a (t : ℝ) := 1 + h t ^ 2
  let x (t : ℝ) := a t * sin t
  let f (t : ℝ) := (8 * sin t ^ 4 + 16 * h t * sin t * cos t) / a t
  let g (t : ℝ) := 4 * h t * sin t ^ 2 * sin t + a t * cos t
  have hd (t : ℝ) : HasDerivAt h (2 * sin t ^ 2) t :=
    ((hasDerivAt_id t).sub ((hasDerivAt_sin t).mul (hasDerivAt_cos t))).congr_deriv (by nlinarith [sin_sq_add_cos_sq t])
  have ad (t : ℝ) : HasDerivAt a (4 * h t * sin t ^ 2) t :=
    (((hd t).pow 2).const_add 1).congr_deriv (by norm_num; ring)
  have xd (t : ℝ) : HasDerivAt x (g t) t := (ad t).mul (hasDerivAt_sin t)
  have gd (t : ℝ) : HasDerivAt g (8 * sin t ^ 5 + 16 * h t * sin t ^ 2 * cos t - a t * sin t) t :=
    (((((hd t).const_mul 4).mul ((hasDerivAt_sin t).pow 2)).mul (hasDerivAt_sin t)).add
      ((ad t).mul (hasDerivAt_cos t))).congr_deriv (by norm_num; ring)
  have ode (t : ℝ) : deriv (deriv x) t = -x t + f t * x t := by
    rw [show deriv x = g from funext fun z => (xd z).deriv, (gd t).deriv]
    simp only [x, f, a]; field_simp [show 1 + h t ^ 2 ≠ 0 by positivity]; ring
  have sm {e : ℝ} (he : 0 < e) (t : ℝ) (ht : 2 + 24 / e ≤ |t|) : dist (f t) 0 < e := by
    have hb : |sin t * cos t| ≤ 1 := by
      rw [abs_mul]; simpa using mul_le_mul (abs_sin_le_one t) (abs_cos_le_one t) (abs_nonneg _) zero_le_one
    have hh := abs_add_le (h t) (sin t * cos t)
    rw [show h t + sin t * cos t = t by dsimp [h]; ring] at hh
    have H1 : 1 ≤ |h t| := by have : 0 ≤ 24 / e := (div_pos (by norm_num) he).le; linarith
    have H2 : 24 < |h t| * e := by have := (div_lt_iff₀ he).1 (by linarith : 24 / e < |h t|); linarith
    have hn : |8 * sin t ^ 4 + 16 * h t * sin t * cos t| ≤ 8 + 16 * |h t| := by
      calc _ ≤ |8 * sin t ^ 4| + |16 * h t * sin t * cos t| := abs_add_le _ _
        _ = 8 * |sin t| ^ 4 + 16 * |h t| * |sin t| * |cos t| := by norm_num [abs_mul, abs_pow]
        _ ≤ 8 * 1 ^ 4 + 16 * |h t| * 1 * 1 := by gcongr <;> first | exact abs_sin_le_one _ | exact abs_cos_le_one _
        _ = _ := by ring
    have ha : 0 < a t := by dsimp [a]; positivity
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ha]
    refine (div_lt_iff₀ ha).2 (hn.trans_lt ?_); dsimp [a]; nlinarith [sq_abs (h t)]
  have top : Tendsto f atTop (𝓝 0) := Metric.tendsto_nhds.2 fun e he => eventually_atTop.2 ⟨2 + 24 / e, fun t ht => sm he t (ht.trans (le_abs_self _))⟩
  have bot : Tendsto f atBot (𝓝 0) := Metric.tendsto_nhds.2 fun e he => eventually_atBot.2 ⟨-(2 + 24 / e), fun t ht => sm he t (by linarith [neg_le_abs t])⟩
  obtain ⟨A, φ, B, ψ, _, hb⟩ := claim 1 one_pos f x bot top (by dsimp [x, a, h]; fun_prop) (by simpa using ode)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hb 1 one_pos)
  obtain ⟨n, hn⟩ := exists_nat_gt (max M (|B| + 1))
  let t : ℝ := π / 2 + n * (2 * π)
  have hn' : (n : ℝ) ≤ t := by dsimp [t]; nlinarith [pi_gt_three, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ 2 * π - 1 by linarith [pi_gt_three])]
  have H := hM t (((le_max_left ..).trans hn.le).trans hn')
  simp [Real.dist_eq, x, a, h, show sin t = 1 by simp [t, sin_add_nat_mul_two_pi], show cos t = 0 by simp [t, cos_add_nat_mul_two_pi]] at H
  have hh := le_abs_self (1 + t ^ 2 - B * sin (t + ψ))
  have bnd : B * sin (t + ψ) ≤ |B| := (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (t + ψ)) (abs_nonneg B))
  have ht : |B| + 1 < t := ((le_max_right M (|B| + 1)).trans_lt hn).trans_le hn'
  nlinarith [abs_nonneg B, sq_nonneg (t - 1)]
