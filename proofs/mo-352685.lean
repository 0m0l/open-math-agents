import OMAStatements.S_mo_352685

/-!
Source: https://mathoverflow.net/questions/352685
Credit: @Kay0k1

Four-sample alternating signal: normalized DFT (order one of fractional Fourier) has zero Shannon entropy, strictly below orthonormal Haar. Energies are normalized by total signal energy; no universal dominance.
-/

open OMA.S_mo_352685

theorem OMA.solution : type_of% @OMA.S_mo_352685.main := by
  intro a ha
  dsimp only
  have u : (a - -a)^2 / (2*(a^2+(-a)^2+a^2+(-a)^2)) = (1:ℝ)/2 := by
    field_simp <;> ring
  have v : (a - -a + a - -a)^2 / (4*(a^2+(-a)^2+a^2+(-a)^2)) = (1:ℝ) := by
    field_simp <;> ring
  rw [u,v,show a + -a - a - -a = 0 by ring]
  simp only [add_neg_cancel, zero_add, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, zero_mul, Real.log_one, mul_zero, add_zero]
  linarith [Real.log_neg (show (0:ℝ) < 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)]
