import OMAStatements.S_mo_422025
import Mathlib
open MeasureTheory
open scoped NNReal InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_422025.main := by
  intro ε δ hε hεδ Ω _ P _ ⟨X, hLp, hcov⟩
  lift ε to ℝ≥0 using hε.le
  have hδ := hε.trans hεδ
  let Y s := (hLp s).toLp
  have hY s t : ⟪Y s, Y t⟫_ℝ = Real.log (δ / max (ε : ℝ) (min |(t : ℝ) - s| δ)) := by
    rw [← hcov, L2.inner_def]
    exact integral_congr_ae (by filter_upwards [(hLp s).coeFn_toLp, (hLp t).coeFn_toLp] with ω hs ht; simp [Y, hs, ht, mul_comm])
  have hall (n : ℕ) : Y 0 = Y (n * ε) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ih, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, inner_sub_right, inner_sub_right, hY, hY, hY, hY]; simp [add_mul, hεδ.le, hδ.le]
  obtain ⟨n, hn⟩ := exists_nat_ge (δ / ε)
  have := hY 0 (n * ε)
  rw [← hall, hY] at this
  simp [hεδ.le, hδ.le, hδ.ne', hε.ne', min_eq_right ((div_le_iff₀ hε).1 hn)] at this
  have := (one_lt_div hε).2 hεδ
  grind
