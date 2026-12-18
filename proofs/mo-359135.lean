import OMAStatements.S_mo_359135
import Mathlib
-- Credit: @pankajarm

lemma x214_key (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) (z : ℂ) (v : H) :
    inner ℂ v (A v - z • v) = inner ℂ v (A v) - z * ((‖v‖ : ℂ) ^ 2) := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  rfl

lemma x214_lower (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) (z : ℂ)
    (hA : ∀ v : H, (inner ℂ v (A v)).im = 0 ∧ 0 ≤ (inner ℂ v (A v)).re) (v : H) :
    |z.im| * ‖v‖ ^ 2 ≤ ‖v‖ * ‖A v - z • v‖ := by
  have h1 := x214_key H A z v
  have him : (inner ℂ v (A v - z • v)).im = - z.im * ‖v‖ ^ 2 := by
    rw [h1]
    simp [Complex.sub_im, Complex.mul_im, (hA v).1]
    norm_cast
    simp [pow_two]
  have hcs : ‖inner ℂ v (A v - z • v)‖ ≤ ‖v‖ * ‖A v - z • v‖ := norm_inner_le_norm _ _
  have hab : |(inner ℂ v (A v - z • v)).im| ≤ ‖inner ℂ v (A v - z • v)‖ := Complex.abs_im_le_norm _
  rw [him] at hab
  have : |-z.im * ‖v‖ ^ 2| = |z.im| * ‖v‖ ^ 2 := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
  linarith

lemma x214_lower' (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) (z : ℂ)
    (hA : ∀ v : H, (inner ℂ v (A v)).im = 0 ∧ 0 ≤ (inner ℂ v (A v)).re) (v : H) :
    |z.im| * ‖v‖ ≤ ‖A v - z • v‖ := by
  have h := x214_lower H A z hA v
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
  · rw [← h0]; simp
  · have : ‖v‖ * (|z.im| * ‖v‖) ≤ ‖v‖ * ‖A v - z • v‖ := by nlinarith
    exact le_of_mul_le_mul_left this hpos

lemma x214_upper (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) (z : ℂ)
    (hA : ∀ v : H, (inner ℂ v (A v)).im = 0 ∧ 0 ≤ (inner ℂ v (A v)).re) (hz : z.im ≠ 0)
    (v : H) :
    (inner ℂ v (A v)).re ≤ (1 / |z.im| + |z.re| / |z.im| ^ 2) * ‖A v - z • v‖ ^ 2 := by
  have h1 := x214_key H A z v
  have hre : (inner ℂ v (A v)).re = (inner ℂ v (A v - z • v)).re + z.re * ‖v‖ ^ 2 := by
    rw [h1]
    simp [Complex.sub_re, Complex.mul_re]
    norm_cast
    simp [pow_two]
  have hcs : ‖inner ℂ v (A v - z • v)‖ ≤ ‖v‖ * ‖A v - z • v‖ := norm_inner_le_norm _ _
  have hab : (inner ℂ v (A v - z • v)).re ≤ ‖inner ℂ v (A v - z • v)‖ := Complex.re_le_norm _
  have hzr : z.re * ‖v‖ ^ 2 ≤ |z.re| * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hl := x214_lower' H A z hA v
  have hpos : 0 < |z.im| := abs_pos.mpr hz
  set w := ‖A v - z • v‖
  set n := ‖v‖
  have hn : n ≤ w / |z.im| := by rw [le_div_iff₀ hpos]; linarith
  have hn0 : 0 ≤ n := norm_nonneg _
  have hw0 : 0 ≤ w := norm_nonneg _
  have e1 : n * w ≤ w / |z.im| * w := mul_le_mul_of_nonneg_right hn hw0
  have e2 : |z.re| * n ^ 2 ≤ |z.re| * (w / |z.im|) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0 hn 2) (abs_nonneg _)
  have : (1 / |z.im| + |z.re| / |z.im| ^ 2) * w ^ 2 = w / |z.im| * w + |z.re| * (w / |z.im|) ^ 2 := by
    field_simp
  rw [hre, this]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_359135.main := by
  intro H _ _ A z hA hz
  refine ⟨x214_lower' H A z hA, x214_upper H A z hA hz, ?_⟩
  intro a b hab
  have h := x214_lower' H A z hA (a - b)
  have : A (a - b) - z • (a - b) = 0 := by
    have e : A (a - b) - z • (a - b) = (A a - z • a) - (A b - z • b) := by
      rw [map_sub, smul_sub]; abel
    rw [e]; exact sub_eq_zero.mpr hab
  rw [this, norm_zero] at h
  have hpos : 0 < |z.im| := abs_pos.mpr hz
  have : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)
