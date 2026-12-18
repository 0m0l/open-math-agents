import OMAStatements.S_mo_185406
import Mathlib
-- Credit: @pankajarm

open Real

namespace OMA.X242w3e

theorem c2_facts (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) :
    Differentiable ℝ h ∧ Differentiable ℝ (deriv h) ∧ Continuous (deriv h) ∧
      Continuous (deriv (deriv h)) := by
  have h1 := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) h from hh)
  have h2 := contDiff_one_iff_deriv.mp h1.2.2
  exact ⟨h1.1, h2.1, h2.1.continuous, h2.2⟩

theorem ibp (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) (n : ℕ) (hn : 0 < n) :
    (n:ℝ)^2 * OMA.S_mo_185406.coeff h n = deriv h π * cos (n * π) - deriv h 0
      - ∫ x in (0:ℝ)..π, deriv (deriv h) x * cos (n * x) := by
  obtain ⟨d0, d1, c1, c2⟩ := c2_facts h hh
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- first integration by parts
  have e1 : ∫ x in (0:ℝ)..π, h x * cos (n * x) =
      h π * (sin (n * π) / n) - h 0 * (sin (n * 0) / n)
        - ∫ x in (0:ℝ)..π, deriv h x * (sin (n * x) / n) := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := h) (u' := deriv h)
      (v := fun x => sin (n * x) / n) (v' := fun x => cos (n * x)) ?_ ?_ ?_ ?_
    · intro x _; exact (d0 x).hasDerivAt
    · intro x _
      have h1 : HasDerivAt (fun x : ℝ => (n:ℝ) * x) n x := by
        simpa using (hasDerivAt_id x).const_mul (n:ℝ)
      have := h1.sin.div_const (n:ℝ)
      convert this using 1
      field_simp
    · exact c1.intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun x : ℝ => cos (n * x)).intervalIntegrable _ _
  have e2 : ∫ x in (0:ℝ)..π, deriv h x * sin (n * x) =
      deriv h π * (-cos (n * π) / n) - deriv h 0 * (-cos (n * 0) / n)
        - ∫ x in (0:ℝ)..π, deriv (deriv h) x * (-cos (n * x) / n) := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := deriv h)
      (u' := deriv (deriv h))
      (v := fun x => -cos (n * x) / n) (v' := fun x => sin (n * x)) ?_ ?_ ?_ ?_
    · intro x _; exact (d1 x).hasDerivAt
    · intro x _
      have h1 : HasDerivAt (fun x : ℝ => (n:ℝ) * x) n x := by
        simpa using (hasDerivAt_id x).const_mul (n:ℝ)
      have := h1.cos.neg.div_const (n:ℝ)
      convert this using 1
      · funext y; simp [neg_div]
      · field_simp
    · exact c2.intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun x : ℝ => sin (n * x)).intervalIntegrable _ _
  have s0 : sin ((n:ℝ) * π) = 0 := sin_nat_mul_pi n
  have e1' : ∫ x in (0:ℝ)..π, deriv h x * (sin (n * x) / n) =
      (∫ x in (0:ℝ)..π, deriv h x * sin (n * x)) / n := by
    rw [← intervalIntegral.integral_div]; congr 1; ext x; ring
  have e2' : ∫ x in (0:ℝ)..π, deriv (deriv h) x * (-cos (n * x) / n) =
      -(∫ x in (0:ℝ)..π, deriv (deriv h) x * cos (n * x)) / n := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]; congr 1; ext x; ring
  unfold OMA.S_mo_185406.coeff
  rw [e1, e1', e2, e2', s0]
  simp only [mul_zero, sin_zero, cos_zero]
  field_simp
  ring

theorem coeff_id (n : ℕ) (hn : 0 < n) :
    (n:ℝ)^2 * OMA.S_mo_185406.coeff (fun x => x) n = cos (n * π) - 1 := by
  rw [ibp (fun x => x) contDiff_id n hn]
  simp

theorem odd_cos (k : ℕ) : cos (((2 * k + 1 : ℕ) : ℝ) * π) = -1 := by
  have : (((2 * k + 1 : ℕ) : ℝ) * π) = π + (k : ℤ) * (2 * π) := by push_cast; ring
  rw [this, cos_add_int_mul_two_pi, cos_pi]

theorem solution' : type_of% @OMA.S_mo_185406.main := by
  rintro ⟨g, hg, hcoef⟩
  obtain ⟨-, -, -, c2⟩ := c2_facts g hg
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := π)).exists_bound_of_continuousOn
    c2.continuousOn
  have key : ∀ k : ℕ, 2 * ((2 * k + 1 : ℕ) : ℝ) ≤ |deriv g π| + |deriv g 0| + C * π := by
    intro k
    set n : ℕ := 2 * k + 1 with hn
    have hpos : 0 < n := by omega
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have h1 := ibp g hg n hpos
    have h2 := coeff_id n hpos
    rw [hcoef n hpos] at h1
    have hc := odd_cos k
    rw [← hn] at hc
    have h3 : (n:ℝ)^2 * ((n:ℝ) * OMA.S_mo_185406.coeff (fun x => x) n)
        = (n:ℝ) * ((n:ℝ)^2 * OMA.S_mo_185406.coeff (fun x => x) n) := by ring
    rw [h3, h2, hc] at h1
    have hI : ‖∫ x in (0:ℝ)..π, deriv (deriv g) x * cos (n * x)‖ ≤ C * |π - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le pi_pos.le] at hx
      have := hC x ⟨hx.1.le, hx.2⟩
      rw [norm_mul]
      have hcos : ‖cos ((n:ℝ) * x)‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
      have hC0 : 0 ≤ ‖deriv (deriv g) x‖ := norm_nonneg _
      nlinarith
    rw [sub_zero, abs_of_pos pi_pos, Real.norm_eq_abs] at hI
    obtain ⟨a1, a1'⟩ := abs_le.1 hI
    have a2 := le_abs_self (deriv g π)
    have a3 := le_abs_self (deriv g 0)
    have a4 := neg_abs_le (deriv g 0)
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (|deriv g π| + |deriv g 0| + C * π)
  have := key k
  push_cast at this
  have : (0:ℝ) ≤ k := Nat.cast_nonneg k
  linarith

end OMA.X242w3e

theorem OMA.solution : type_of% @OMA.S_mo_185406.main := OMA.X242w3e.solution'
