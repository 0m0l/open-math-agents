import OMAStatements.S_mo_202174
import Mathlib

/-!
Disproof at `z = 0`: the left side is `(1/π) · 2π = 2`, while the series has only its `n = 0`
term `1`, so the right side is `1`. (The question's normalisation of `I₀` is twice the standard
one.)
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202174.main) := by
  intro h
  have h0 := h 0
  have hs : (∑' n : ℕ, (ascPochhammer ℝ n).eval (1 / 2) * (2 * (0 : ℝ)) ^ n /
      ((ascPochhammer ℝ n).eval 1 * (n.factorial : ℝ))) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  rw [hs] at h0
  simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    neg_zero, sub_zero] at h0
  have hpi := Real.pi_pos
  field_simp at h0
  linarith
