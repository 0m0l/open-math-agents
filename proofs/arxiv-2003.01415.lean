import OMAStatements.S_arxiv_2003_01415
import Mathlib

open MeasureTheory Set OMA.S_arxiv_2003_01415

private lemma bound {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (g : X → ℝ) (A : ℝ) (hA : 0 ≤ A) (hg : ∀ y, |g y| ≤ A) : |-(Real.log (∫ y, Real.exp (g y) ∂μ))| ≤ A := by
  by_cases hi : Integrable (fun y => Real.exp (g y)) μ
  · have lo := integral_mono (integrable_const (μ := μ) (Real.exp (-A))) hi (fun y => Real.exp_le_exp.mpr (abs_le.mp (hg y)).1)
    have up := integral_mono hi (integrable_const (μ := μ) (Real.exp A)) (fun y => Real.exp_le_exp.mpr (abs_le.mp (hg y)).2)
    simp only [integral_const, probReal_univ, one_smul] at lo up
    have L := Real.log_le_log (Real.exp_pos _) lo
    have U := Real.log_le_log ((Real.exp_pos _).trans_le lo) up
    simp only [Real.log_exp] at L U
    norm_num [softTransform] at *
    grind
  · simp [integral_undef hi, hA]

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415.main := by
  intro X _ _ _ _ c hc μ ν _ _ f x
  let M := sSup (range c)
  have hM (p : X × X) : c p ≤ M := le_csSup (isCompact_range c.continuous).bddAbove (mem_range_self p)
  have h0 := (hc (x,x)).trans (hM (x,x))
  have step (g : X → ℝ) (A : ℝ) (hA : 0 ≤ A) (hg : ∀ y, |g y| ≤ A) (ρ : Measure X) [IsProbabilityMeasure ρ] (z : X) : |softTransform c ρ g z| ≤ A + M := by
    apply bound ρ _ _ (add_nonneg hA h0)
    intro y
    exact (abs_sub _ _).trans (add_le_add (hg y) (by rw [abs_of_nonneg (hc _)]; exact hM _))
  have h := step _ _ (add_nonneg (norm_nonneg f) h0) (step f _ (norm_nonneg f) (f.norm_coe_le_norm) μ) ν x
  change _ ≤ ‖f‖ + 2 * M
  linarith
