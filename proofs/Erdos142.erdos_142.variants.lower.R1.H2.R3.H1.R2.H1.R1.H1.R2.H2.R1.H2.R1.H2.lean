import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1

-- Credit: @rautej1

namespace DiagonalBound

open Real Filter

/-- Scalar inversion with an explicit rate and no loss in the exponent.
The estimate is pointwise, and the exponent K may be any positive real. -/
theorem pointwise {p m D K : ℝ} (hp : 1 ≤ p) (hm : 0 < m) (hmp : m ≤ p)
    (hD : 0 < D) (hK : 0 < K)
    (h : p^2 * exp (-D * (1 + log (p/m)) ^ K) ≤ m) :
    m ≤ exp 1 * p * exp (-(D ^ K⁻¹)⁻¹ * log p ^ K⁻¹) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hx : 0 ≤ 1 + log (p/m) :=
    add_nonneg zero_le_one (log_nonneg ((one_le_div hm).mpr hmp))
  have hl : log p ≤ D * (1 + log (p/m)) ^ K := by
    apply (log_le_iff_le_exp hp0).mpr
    have hh := h.trans hmp
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), sq] at hh
    exact (mul_le_mul_iff_right₀ hp0).mp hh
  have hr := rpow_le_rpow (log_nonneg hp) hl (inv_nonneg.mpr hK.le)
  rw [mul_rpow hD.le (rpow_nonneg hx _), rpow_rpow_inv hx hK.ne'] at hr
  have hu : (D ^ K⁻¹)⁻¹ * log p ^ K⁻¹ ≤ 1 + log (p/m) :=
    (inv_mul_le_iff₀ (rpow_pos_of_pos hD _)).mpr hr
  rw [log_div hp0.ne' hm.ne'] at hu
  calc
    m = exp (log m) := (exp_log hm).symm
    _ ≤ exp (1 + log p + -(D ^ K⁻¹)⁻¹ * log p ^ K⁻¹) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_add, exp_add, exp_log hp0]

theorem decay (D K : ℝ) (hD : 0 < D) (hK : 0 < K) :
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ᶠ p : ℕ in atTop, ∀ m : ℕ, m ≤ p →
        (0 < m → (p : ℝ) ^ 2 * exp (-D * (1 + log ((p : ℝ) / m)) ^ K) ≤ m) →
        (m : ℝ) ≤ C * (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) := by
  refine ⟨exp 1, (D ^ K⁻¹)⁻¹, K⁻¹, exp_pos _, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
  intro m hm h
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [Nat.cast_zero]
    positivity
  exact pointwise (by exact_mod_cast hp) (by exact_mod_cast hm0) (by exact_mod_cast hm)
    hD hK (h hm0)

end DiagonalBound

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  exact fun D K hd hk => DiagonalBound.decay D K hd (zero_lt_one.trans_le hk)

