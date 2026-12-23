import OMAStatements.S_mo_83311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83311.main := by
  intro f
  have i := mul_right_injective₀ (M₀ := ℕ) two_ne_zero
  have T (w : ℂ) (h : ‖w‖ ≤ 1) := by
    have S : Summable fun n : ℕ => w ^ (n ^ 2) / (n : ℂ) ^ 2 :=
      .of_norm_bounded (Real.summable_one_div_nat_pow.2 one_lt_two) fun n => by
        simpa using div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg w) h) (sq_nonneg (n:ℝ))
    exact tsum_even_add_odd (f := fun n : ℕ => w ^ (n ^ 2) / (n : ℂ) ^ 2) (S.comp_injective i) (S.comp_injective ((add_left_injective 1).comp i))
  have R (w a : ℂ) (ha : a ^ 4 = 1) (hw : ‖w‖ ≤ 1) (h : ‖a * w‖ ≤ 1) :
      f (a * w) = a * f w + (1 - a) / 4 * f (w ^ 4) := by
    have E (k : ℕ) : w ^ ((2 * k) ^ 2) / ((2 * k : ℕ) : ℂ) ^ 2 = 1 / 4 * ((w ^ 4) ^ (k ^ 2) / (k : ℂ) ^ 2) := by
      rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, pow_mul]; push_cast; ring
    have F (k : ℕ) : (a * w) ^ ((2 * k) ^ 2) = w ^ ((2 * k) ^ 2) := by
      rw [mul_pow, show (2 * k) ^ 2 = 4 * k ^ 2 by ring, pow_mul, ha]; ring
    have O (k : ℕ) : (a * w) ^ ((2 * k + 1) ^ 2) = a * w ^ ((2 * k + 1) ^ 2) := by
      rw [mul_pow, show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring, pow_succ, pow_mul, ha]; ring
    simp only [f]
    rw [← T _ h, ← T _ hw]
    simp only [F, E, O, mul_div_assoc, tsum_mul_left]
    ring
  intro z hz
  have h1 := R z (-1) (by norm_num) hz (by simpa)
  have h2 := R 1 (-1) (by norm_num) (by simp) (by simp)
  refine ⟨by rw [neg_eq_neg_one_mul, h1]; ring, R z _ (by norm_num [pow_succ]) hz (by simpa), ?_⟩
  simp at h1 h2
  linear_combination h1 - h2
