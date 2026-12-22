import OMAStatements.S_mo_281036
import Mathlib

open OMA.S_mo_281036

theorem OMA.solution : type_of% @OMA.S_mo_281036.main := by
  intro s hs
  set σ := s.re with hσ
  set r := Real.exp (-σ / 4) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set f : ℤ → ℝ := fun n => r ^ n.natAbs with hf
  have hfs : Summable f := by
    apply Summable.of_nat_of_neg
    · simpa [f] using summable_geometric_of_lt_one hr0 hr1
    · simpa [f] using summable_geometric_of_lt_one hr0 hr1
  have hF : Summable (fun k : ℤ × ℤ => (2 / σ) * (f k.1 * f k.2)) :=
    (hfs.mul_of_nonneg hfs (fun n => pow_nonneg hr0 _) (fun n => pow_nonneg hr0 _)).mul_left _
  apply Summable.of_norm_bounded (hF.comp_injective Subtype.val_injective)
  rintro ⟨⟨a, b⟩, hk⟩
  simp only [term, Function.comp]
  set A := absK (a, b) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-s * (A : ℂ)).re = -(σ * A) := by simp [Complex.mul_re, hσ]
  rw [hre]
  have h1 : |A / (g (a, b) : ℝ)| ≤ A := by
    rw [abs_of_nonneg (div_nonneg hA0 (Nat.cast_nonneg _))]
    rcases Nat.eq_zero_or_pos (g (a, b)) with h | h
    · rw [h]; simp [hA0]
    · exact div_le_self hA0 (by exact_mod_cast h)
  have h2 : A ≤ (2 / σ) * Real.exp (σ * A / 2) := by
    have := Real.add_one_le_exp (σ * A / 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    nlinarith
  have h3 : (|(a : ℝ)| + |(b : ℝ)|) / 2 ≤ A := by
    rw [hA, absK]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_abs (a : ℝ), sq_abs (b : ℝ), sq_nonneg (|(a : ℝ)| - |(b : ℝ)|)]
  have h4 : f a * f b = Real.exp (-σ / 4 * (|(a : ℝ)| + |(b : ℝ)|)) := by
    simp only [hf, hr, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_natAbs, Int.cast_abs]
    congr 1; ring
  rw [h4]
  have h5 : Real.exp (σ * A / 2) * Real.exp (-(σ * A)) ≤
      Real.exp (-σ / 4 * (|(a : ℝ)| + |(b : ℝ)|)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc |A / (g (a, b) : ℝ)| * Real.exp (-(σ * A))
      ≤ A * Real.exp (-(σ * A)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ (2 / σ) * Real.exp (σ * A / 2) * Real.exp (-(σ * A)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ ≤ (2 / σ) * Real.exp (-σ / 4 * (|(a : ℝ)| + |(b : ℝ)|)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h5 (by positivity)
