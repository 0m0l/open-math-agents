import OMAStatements.S_mo_227552

/-!
Proof of OMA.S_mo_227552.main.

For `k ≥ 2`, `ζ(k) = ∑ 1/n^k ≥ 1` (the `n = 1` term), so `‖term x j‖ ≤ ‖x‖^(j+1) / j!`, the
terms of an exponential series. This gives summability, and on each ball `‖w‖ < R` the bound
`R^(j+1)/j!` is uniform, so the sum is holomorphic there
(`Complex.differentiableOn_tsum_of_summable_norm`).
-/

namespace OMA.P_mo_227552

open OMA.S_mo_227552

lemma zeta_ge (k : ℕ) (hk : 1 < k) : 1 ≤ ‖riemannZeta k‖ := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ k) := Real.summable_one_div_nat_pow.2 hk
  have e : riemannZeta k = ((∑' n : ℕ, 1 / (n : ℝ) ^ k : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hk, Complex.ofReal_tsum]
    push_cast
    rfl
  have h1 : (1 : ℝ) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ k := by
    have := hs.le_tsum 1 (fun j _ => by positivity)
    simpa using this
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact h1.trans (le_abs_self _)

lemma term_le (x : ℂ) (j : ℕ) : ‖term x j‖ ≤ ‖x‖ ^ (j + 1) / (j.factorial : ℝ) := by
  unfold term
  have hz := zeta_ge (2 * (j + 1)) (by omega)
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
  have hpos : (0 : ℝ) ≤ ‖x‖ ^ (j + 1) := by positivity
  calc ‖x‖ ^ (j + 1) / ((j.factorial : ℝ) * ‖riemannZeta ((2 * (j + 1) : ℕ) : ℂ)‖)
      ≤ ‖x‖ ^ (j + 1) / ((j.factorial : ℝ) * 1) := by
        gcongr
    _ = ‖x‖ ^ (j + 1) / (j.factorial : ℝ) := by rw [mul_one]

lemma summable_bound (R : ℝ) : Summable (fun j : ℕ => R ^ (j + 1) / (j.factorial : ℝ)) := by
  have := (Real.summable_pow_div_factorial R).mul_left R
  refine this.congr fun j => ?_
  rw [pow_succ]
  ring

end OMA.P_mo_227552

open OMA.P_mo_227552 OMA.S_mo_227552 in
theorem OMA.solution : type_of% @OMA.S_mo_227552.main := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · exact Summable.of_norm_bounded (summable_bound ‖x‖) (term_le x)
  · set R := ‖x‖ + 1 with hR
    have hU : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
    have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' j : ℕ, term w j) (Metric.ball (0 : ℂ) R) := by
      refine Complex.differentiableOn_tsum_of_summable_norm (summable_bound R) (fun j => ?_) hU
        (fun j w hw => ?_)
      · unfold term
        exact (by fun_prop : Differentiable ℂ fun w : ℂ =>
          (-w) ^ (j + 1) / ((j.factorial : ℂ) * riemannZeta ((2 * (j + 1) : ℕ) : ℂ))).differentiableOn
      · refine (term_le w j).trans ?_
        rw [Metric.mem_ball, dist_zero_right] at hw
        gcongr
    have hx : x ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, hR]; linarith
    have := (hd.differentiableAt (hU.mem_nhds hx)).neg
    exact this
