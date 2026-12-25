import OMAStatements.S_mo_111564

/-!
Source: https://mathoverflow.net/questions/111564
Credit: @Kay0k1

Unramified spherical component only, up to normalization. For the three
positive roots of split A2, analyze the reciprocal squared Macdonald
c-function in unitary Satake coordinates. Prove it descends through
common unit scaling (the projective dual torus for SL3), vanishes exactly
on the root walls and is positive elsewhere. This does not derive the
Plancherel formula or treat nonspherical representations.
-/

open OMA.S_mo_111564

theorem OMA.solution : type_of% @OMA.S_mo_111564.main := by
  intro p hp x y z hx hy hz
  constructor
  · intro u hu
    have h (a b : ℂ) : factor p (u*a) (u*b) = factor p a b := by
      unfold factor
      rw [mul_left_comm (p : ℂ)⁻¹ u, ← mul_sub, ← mul_sub, norm_mul, norm_mul, hu,
        one_mul, one_mul]
    simp only [density, h]
  have f (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      factor p a b = 0 ↔ a = b := by
    have h : a - (p : ℂ)⁻¹ * b ≠ 0 := by
      intro e
      have he := congrArg norm (sub_eq_zero.mp e)
      rw [ha, norm_mul, norm_inv, Complex.norm_natCast, hb, mul_one] at he
      exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)).ne he.symm
    simp [factor, div_eq_zero_iff, h, sub_eq_zero]
  have e : density p x y z = 0 ↔ x = y ∨ x = z ∨ y = z := by
    simp only [density, mul_eq_zero, f x y hx hy, f x z hx hz, f y z hy hz, or_assoc]
  have hn : 0 ≤ density p x y z := by unfold density factor; positivity
  exact ⟨e, by rw [lt_iff_le_and_ne, and_iff_right hn, ne_comm, Ne, e]; tauto⟩
