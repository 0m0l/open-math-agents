import OMAStatements.S_arxiv_2304_10344
import Mathlib
open OMA.S_arxiv_2304_10344 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_10344.main := by
  intro σ α hσ hα b hb_pos hb_mono hb_right
  have hγ : 0 < σ ^ 2 / (2 * α) := by positivity
  refine ⟨?_, ?_⟩
  · intro p hp q hq hpq
    have hp1 : 0 < 1 - p := by linarith [hp.2]
    have hq1 : 0 < 1 - q := by linarith [hq.2]
    have hp0 : 0 < p := hp.1
    have hr : p / (1 - p) < q / (1 - q) := by
      rw [div_lt_div_iff₀ hp1 hq1]; nlinarith
    have hrp : 0 < p / (1 - p) := div_pos hp0 hp1
    have h1 : (p / (1 - p)) ^ (σ ^ 2 / (2 * α)) < (q / (1 - q)) ^ (σ ^ 2 / (2 * α)) :=
      Real.rpow_lt_rpow hrp.le hr hγ
    have h0 : 0 < (p / (1 - p)) ^ (σ ^ 2 / (2 * α)) := Real.rpow_pos_of_pos hrp _
    have hbp := hb_pos p hp
    have hbq := hb_pos q hq
    have hbm : b q ≤ b p := hb_mono hp hq hpq.le
    have h2 : (p / (1 - p)) ^ (σ ^ 2 / (2 * α)) / b p <
        (q / (1 - q)) ^ (σ ^ 2 / (2 * α)) / b q := by
      calc (p / (1 - p)) ^ (σ ^ 2 / (2 * α)) / b p
          ≤ (p / (1 - p)) ^ (σ ^ 2 / (2 * α)) / b q :=
            div_le_div_of_nonneg_left h0.le hbq hbm
        _ < (q / (1 - q)) ^ (σ ^ 2 / (2 * α)) / b q := div_lt_div_of_pos_right h1 hbq
    unfold transformedBoundary
    exact Real.log_lt_log (by positivity) h2
  · intro p hp
    have hp1 : 0 < 1 - p := by linarith [hp.2]
    have hrp : 0 < p / (1 - p) := div_pos hp.1 hp1
    have hg : ContinuousAt (fun x : ℝ => (x / (1 - x)) ^ (σ ^ 2 / (2 * α))) p := by
      apply ContinuousAt.rpow_const
      · exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) hp1.ne'
      · left; exact hrp.ne'
    unfold transformedBoundary
    apply ContinuousWithinAt.log
    · exact hg.continuousWithinAt.div (hb_right p hp) (hb_pos p hp).ne'
    · exact (div_pos (Real.rpow_pos_of_pos hrp _) (hb_pos p hp)).ne'
