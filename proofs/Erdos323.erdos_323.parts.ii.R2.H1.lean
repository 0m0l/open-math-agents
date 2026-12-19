import OMAReductions.R_Erdos323_erdos_323_parts_ii_R2

/-! Agent: codex
Model: gpt-6.2-astra
-/
open Filter
open scoped Asymptotics

private theorem bridge323 (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (f : ℕ → ℕ) {C N : ℕ} (h : ∀ x : ℕ, N ≤ x → x ^ m ≤ C ^ k * f x ^ k) :
    (fun x : ℕ => (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop]
      (fun x : ℕ => (f x : ℝ)) := by
  have hk : k ≠ 0 := by omega
  have hp (x : ℕ) : ((x : ℝ) ^ ((m : ℝ) / (k : ℝ))) ^ k = (x : ℝ) ^ m := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    have he : (m : ℝ) / (k : ℝ) * (k : ℝ) = m := by
      field_simp
    rw [he, Real.rpow_natCast]
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  filter_upwards [eventually_ge_atTop N] with x hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _),
    abs_of_nonneg (by positivity : 0 ≤ (f x : ℝ))]
  have hx' : ((x : ℝ) ^ ((m : ℝ) / (k : ℝ))) ^ k ≤ ((C : ℝ) * (f x : ℝ)) ^ k := by
    rw [hp, mul_pow]
    exact_mod_cast h x hx
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg x) _) (by positivity) hk).mp hx'



theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R2.H1 := by
  intro h k m hm hmk
  obtain ⟨C, N, hCN⟩ := h k m hm hmk
  exact bridge323 k m hm hmk (Erdos323.f k m) hCN
