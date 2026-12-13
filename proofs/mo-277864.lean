import OMAStatements.S_mo_277864
import Mathlib

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set θ : ℝ := Real.pi * k / n with hθ
  have hθpos : 0 < θ := by positivity
  have hθlt : θ < Real.pi := by
    rw [hθ, div_lt_iff₀ hn]
    have : (k : ℝ) < n := by exact_mod_cast hkn
    nlinarith [Real.pi_pos]
  have hsinpos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  set w : ℂ := exp (I * ((2 * θ : ℝ) : ℂ)) with hw
  have hsum : ∑ j ∈ Finset.range ℓ, exp (2 * Real.pi * I / n) ^ (j * k) =
      ∑ j ∈ Finset.range ℓ, w ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm j k, pow_mul, ← Complex.exp_nat_mul, hw]
    congr 2
    rw [hθ]; push_cast
    field_simp
  have hwl : w ^ ℓ = exp (I * ((2 * (ℓ * θ) : ℝ) : ℂ)) := by
    rw [hw, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have key : ‖∑ j ∈ Finset.range ℓ, w ^ j‖ * ‖w - 1‖ = ‖w ^ ℓ - 1‖ := by
    rw [← norm_mul, geom_sum_mul]
  rw [hwl, hw, norm_exp_I_mul_ofReal_sub_one, norm_exp_I_mul_ofReal_sub_one] at key
  rw [hsum]
  have h2 : (2 * θ) / 2 = θ := by ring
  have h3 : (2 * (ℓ * θ)) / 2 = ℓ * θ := by ring
  rw [h2, h3, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two,
    abs_of_pos hsinpos] at key
  have hS : ‖∑ j ∈ Finset.range ℓ, w ^ j‖ = |Real.sin (ℓ * θ)| / Real.sin θ := by
    rw [eq_div_iff hsinpos.ne']; linarith
  rw [hS, div_pow, sq_abs, div_pow]
  congr 2
  rw [hθ]; ring_nf
