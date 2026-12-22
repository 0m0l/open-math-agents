import OMAStatements.S_arxiv_2103_15249
import Mathlib

namespace OMA.S_arxiv_2103_15249.Proof

open Real

theorem cos_sq_sin_pow (m : ℕ) :
    ∫ x in (0)..π, cos x ^ 2 * sin x ^ m = (∫ x in (0)..π, sin x ^ m) / (m + 2) := by
  have h1 : ∫ x in (0)..π, cos x ^ 2 * sin x ^ m =
      (∫ x in (0)..π, sin x ^ m) - ∫ x in (0)..π, sin x ^ (m + 2) := by
    rw [← intervalIntegral.integral_sub]
    · congr 1
      ext x
      rw [cos_sq']
      ring
    · exact (by fun_prop : Continuous fun x => sin x ^ m).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun x => sin x ^ (m + 2)).intervalIntegrable _ _
  rw [h1, integral_sin_pow]
  simp only [sin_zero, sin_pi, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, zero_mul, sub_self, zero_div, zero_add]
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem lower_pt (x : ℝ) : cos x ^ 2 ≤ (π / 2 - x) ^ 2 := by
  rw [← sin_pi_div_two_sub]
  exact sin_sq_le_sq

theorem upper_pt (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ π) :
    (π / 2 - x) ^ 2 ≤ π ^ 2 / 4 * cos x ^ 2 := by
  rw [← sin_pi_div_two_sub]
  have hx : |π / 2 - x| ≤ π / 2 := by
    rw [abs_le]; constructor <;> linarith
  have h := mul_abs_le_abs_sin hx
  have hpi : 0 < π := pi_pos
  have h2 : (2 / π * |π / 2 - x|) ^ 2 ≤ |sin (π / 2 - x)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs, sq_abs] at h2
  have h3 : (π / 2 - x) ^ 2 = π ^ 2 / 4 * ((2 / π) ^ 2 * (π / 2 - x) ^ 2) := by
    field_simp
    ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

end OMA.S_arxiv_2103_15249.Proof

open Real OMA.S_arxiv_2103_15249.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15249.main := by
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hZ : 0 < ∫ x in (0)..π, sin x ^ m := integral_sin_pow_pos m
  set Z := ∫ x in (0)..π, sin x ^ m with hZdef
  have hpi : 0 < π := pi_pos
  have hint : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume 0 π :=
    fun f hf => hf.intervalIntegrable _ _
  have hJ : ∫ θ in (0)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ m =
      (1 / (4 * π ^ 2)) * ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ m := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext θ
    field_simp
    ring
  have hlow : Z / (m + 2) ≤ ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ m := by
    rw [← cos_sq_sin_pow]
    apply intervalIntegral.integral_mono_on hpi.le (hint _ (by fun_prop)) (hint _ (by fun_prop))
    intro x hx
    have hs : 0 ≤ sin x ^ m := pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2) m
    exact mul_le_mul_of_nonneg_right (lower_pt x) hs
  have hup : ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ m ≤ π ^ 2 / 4 * (Z / (m + 2)) := by
    rw [← cos_sq_sin_pow, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hpi.le (hint _ (by fun_prop)) (hint _ (by fun_prop))
    intro x hx
    have hs : 0 ≤ sin x ^ m := pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2) m
    have := mul_le_mul_of_nonneg_right (upper_pt x hx.1 hx.2) hs
    calc (π / 2 - x) ^ 2 * sin x ^ m ≤ π ^ 2 / 4 * cos x ^ 2 * sin x ^ m := this
      _ = π ^ 2 / 4 * (cos x ^ 2 * sin x ^ m) := by ring
  rw [hJ]
  push_cast
  have hm : (0 : ℝ) < m + 2 := by positivity
  set I := ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ m
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have : 1 / Z * (1 / (4 * π ^ 2) * I) * (4 * π ^ 2 * (m + 2)) = I * (m + 2) / Z := by
      field_simp
    rw [this, le_div_iff₀ hZ]
    rw [div_le_iff₀ hm] at hlow
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have : 1 / Z * (1 / (4 * π ^ 2) * I) * (16 * (m + 2)) = 4 * I * (m + 2) / (π ^ 2 * Z) := by
      field_simp
      ring
    rw [this, div_le_iff₀ (by positivity)]
    have h4 : I * (m + 2) ≤ π ^ 2 / 4 * Z := by
      have := mul_le_mul_of_nonneg_right hup hm.le
      calc I * (m + 2) ≤ π ^ 2 / 4 * (Z / (m + 2)) * (m + 2) := this
        _ = π ^ 2 / 4 * Z := by field_simp
    nlinarith
