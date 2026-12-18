import OMAStatements.S_arxiv_2302_12229
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2302_12229

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229.main := by
  intro Ω _ μ _ Y h
  have h1 : complexMGF Y μ 0 = 1 := by simp [complexMGF]
  have h0 : complexCGF Y μ 0 = 0 := by simp [complexCGF, h1]
  have ha : AnalyticAt ℂ (complexCGF Y μ) 0 :=
    (analyticAt_complexMGF (z := 0) h).clog (by rw [h1]; exact Complex.one_mem_slitPlane)
  obtain ⟨r, hr, hb⟩ := ha.exists_ball_analyticOnNhd
  refine ⟨r, hr, hb, fun z hz => ?_⟩
  have hs := Complex.hasSum_taylorSeries_on_ball hb.differentiableOn hz
  have ht := (hasSum_nat_add_iff' 1).2 hs
  simpa [smul_eq_mul, div_eq_mul_inv, h0, mul_comm, mul_left_comm, mul_assoc] using ht
