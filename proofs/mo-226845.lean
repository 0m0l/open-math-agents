import OMAStatements.S_mo_226845
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_226845.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam c S hlam
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun k => c k) (fun k => Real.sqrt (1 + lam k) * c k)
    have h1 : ∀ k ∈ S, c k * (Real.sqrt (1 + lam k) * c k) =
        Real.sqrt (1 + lam k) * (c k) ^ 2 := fun k _ => by ring
    have h2 : ∀ k ∈ S, (Real.sqrt (1 + lam k) * c k) ^ 2 = (1 + lam k) * (c k) ^ 2 := by
      intro k _
      rw [mul_pow, Real.sq_sqrt (by linarith [hlam k])]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2] at hcs
    exact hcs
  · have hint : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∫ x in ε..1, (1 : ℝ) ^ 2 / x = -Real.log ε := by
      intro ε hε hε1
      have hd : ∀ x ∈ Set.uIcc ε 1, HasDerivAt Real.log ((1 : ℝ) ^ 2 / x) x := by
        intro x hx
        rw [Set.uIcc_of_le hε1] at hx
        have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hε hx.1)
        simpa [one_div] using Real.hasDerivAt_log hx0
      have hc : ContinuousOn (fun x : ℝ => (1 : ℝ) ^ 2 / x) (Set.uIcc ε 1) := by
        rw [Set.uIcc_of_le hε1]
        exact continuousOn_const.div continuousOn_id
          (fun x hx => ne_of_gt (lt_of_lt_of_le hε hx.1))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, Real.log_one]
      ring
    refine ⟨hint, ?_⟩
    intro M
    set ε : ℝ := Real.exp (-(max M 0 + 1)) with hε_def
    have hε_pos : 0 < ε := Real.exp_pos _
    have hε_lt1 : ε < 1 := by
      rw [hε_def, Real.exp_lt_one_iff]
      have : 0 ≤ max M 0 := le_max_right M 0
      linarith
    refine ⟨ε, hε_pos, hε_lt1, ?_⟩
    rw [hint ε hε_pos hε_lt1.le, hε_def, Real.log_exp]
    have : M ≤ max M 0 := le_max_left M 0
    linarith
  · intro hsum
    have hsimp : (fun m : ℕ =>
        ((2 * m + 1 : ℕ) : ℝ) * (2 * Real.sqrt 2 / ((2 * m + 1 : ℕ) : ℝ)) ^ 2) =
        (fun m : ℕ => (8 : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) := by
      ext m
      have hm : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hm]
      ring
    rw [hsimp] at hsum
    have hge : ∀ m : ℕ, (4 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (8 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
      intro m
      have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ h1 h2]
      push_cast
      linarith
    have h4 : Summable (fun m : ℕ => (4 : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
      Summable.of_nonneg_of_le (fun m => by positivity) hge hsum
    have h1 : Summable (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      have hm := h4.mul_left (1 / 4 : ℝ)
      refine hm.congr (fun m => ?_)
      ring
    have hshift : Summable (fun n : ℕ => ((n : ℝ) ^ (1 : ℝ))⁻¹) := by
      rw [← summable_nat_add_iff 1]
      refine h1.congr (fun m => ?_)
      simp [one_div]
    rw [Real.summable_nat_rpow_inv] at hshift
    norm_num at hshift
