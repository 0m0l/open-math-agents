import OMAStatements.S_mo_471145

open OMA.S_mo_471145
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_471145.main := by
  intro a ha f
  have hb : Summable (fun n : ℕ => |a (n + 1)| * (2 * ‖f‖)) :=
    ha.mul_right _
  have hc (n : ℕ) : ‖term a f n‖ ≤ |a (n + 1)| * (2 * ‖f‖) := by
    rw [term, norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ ‖Lp.compMeasurePreserving _ (measurePreserving_add_right volume ((n : ℝ) + 1)) f‖ +
          ‖Lp.compMeasurePreserving _ (measurePreserving_sub_right volume ((n : ℝ) + 1)) f‖ :=
        norm_add_le _ _
      _ = _ := by simp [two_mul]
  refine ⟨Summable.of_norm_bounded hb hc, ?_⟩
  calc
    _ ≤ ∑' n, |a (n + 1)| * (2 * ‖f‖) := tsum_of_norm_bounded hb.hasSum hc
    _ = _ := by rw [tsum_mul_right]; ring
