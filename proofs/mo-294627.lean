import OMAStatements.S_mo_294627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294627.main := by
  intro x hx
  set r : ℝ := Real.exp (-(x / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  let g : ℤ → ℝ := fun n => r ^ n.natAbs
  have hg : Summable g := by
    apply Summable.of_nat_of_neg
    · simpa [g] using summable_geometric_of_lt_one hr0 hr1
    · simpa [g] using summable_geometric_of_lt_one hr0 hr1
  have hgg : Summable (fun q : ℤ × ℤ => g q.1 * g q.2) :=
    hg.mul_of_nonneg hg (fun n => pow_nonneg hr0 _) (fun n => pow_nonneg hr0 _)
  refine Summable.of_nonneg_of_le (fun q => (Real.exp_pos _).le) (fun q => ?_) hgg
  obtain ⟨n, m⟩ := q
  have hrpow : ∀ k : ℤ, g k = Real.exp (-(x / 2) * |(k : ℝ)|) := by
    intro k
    simp only [g, hr, ← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]; ring
  simp only
  rw [hrpow, hrpow, ← Real.exp_add, Real.exp_le_exp]
  have hs : (|(n : ℝ)| + |(m : ℝ)|) / 2 ≤ Real.sqrt ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have h1 := sq_abs (n : ℝ)
    have h2 := sq_abs (m : ℝ)
    nlinarith [sq_nonneg (|(n : ℝ)| - |(m : ℝ)|), abs_nonneg (n : ℝ), abs_nonneg (m : ℝ)]
  nlinarith
