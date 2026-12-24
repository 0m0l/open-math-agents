import OMAStatements.S_arxiv_1903_04594

open OMA.S_arxiv_1903_04594
open Set
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_04594.main := by
  intro M _ γ hγ x
  have hdist (s t : ℝ≥0) : dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| := by
    rw [hγ.dist_eq]
    change dist (s : ℝ) (t : ℝ) = _
    exact Real.dist_eq _ _
  have horigin (t : ℝ≥0) : dist (γ 0) (γ t) = (t : ℝ) := by
    rw [hdist, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]
  let f (t : ℝ≥0) : ℝ := (t : ℝ) - dist x (γ t)
  have hmono : Monotone f := by
    intro s t hst
    have hd := dist_triangle x (γ s) (γ t)
    rw [hdist, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst))] at hd
    dsimp [f]
    linarith
  have hbdd : BddAbove (range f) := by
    refine ⟨dist (γ 0) x, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hd := dist_triangle (γ 0) x (γ t)
    rw [horigin] at hd
    change f t ≤ dist (γ 0) x
    dsimp [f]
    linarith
  refine ⟨⨆ t, f t, tendsto_atTop_ciSup hmono hbdd, ?_⟩
  have hinf : (dist (γ 0) x - (⨆ t, f t)) / 2 ≤ Metric.infDist x (range γ) := by
    apply (Metric.le_infDist (range_nonempty γ)).mpr
    rintro _ ⟨t, rfl⟩
    have hs := le_ciSup hbdd t
    have hd := dist_triangle (γ 0) (γ t) x
    rw [horigin, dist_comm (γ t) x] at hd
    dsimp [f] at hs
    linarith
  linarith
