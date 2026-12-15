import OMAStatements.S_arxiv_2610_04944
import Mathlib

-- Problem: Near-Optimal Complexity of Finite-Sum Nonconvex-Strongly-Concave Minimax Optimization
-- Upstream: formal-conjectures statements/arxiv-2610.04944.lean:0 (declaration OMA.S_arxiv_2610_04944.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main := by
  set g : ℝ → ℝ := fun u => u ^ 2 * (u - 1) / (1 + u ^ 2) with hgdef
  have hden : ∀ u : ℝ, (1 + u ^ 2) ≠ 0 := fun u => by positivity
  have hgc : Continuous g := by
    apply Continuous.div (by fun_prop) (by fun_prop) hden
  have hPdef : OMA.S_arxiv_2610_04944.potential = fun t => 120 * ∫ u in (1:ℝ)..t, g u := rfl
  have hP : ∀ t, HasDerivAt OMA.S_arxiv_2610_04944.potential (120 * g t) t := by
    intro t
    rw [hPdef]
    exact ((hgc.integral_hasStrictDerivAt 1 t).hasDerivAt).const_mul 120
  have hderiv : deriv OMA.S_arxiv_2610_04944.potential = fun t => 120 * g t :=
    funext fun t => (hP t).deriv
  have hg' : ∀ t : ℝ, HasDerivAt g ((t ^ 4 + 3 * t ^ 2 - 2 * t) / (1 + t ^ 2) ^ 2) t := by
    intro t
    have hnum : HasDerivAt (fun u : ℝ => u ^ 2 * (u - 1)) (2 * t * (t - 1) + t ^ 2) t := by
      refine ((hasDerivAt_pow 2 t).mul ((hasDerivAt_id' t).sub_const 1)).congr_deriv ?_
      simp
    have hdD : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * t) t := by
      refine ((hasDerivAt_pow 2 t).const_add 1).congr_deriv ?_
      simp
    have h := hnum.div hdD (hden t)
    refine h.congr_deriv ?_
    have := hden t
    field_simp
    ring
  have hD2 : ∀ t : ℝ, HasDerivAt (deriv OMA.S_arxiv_2610_04944.potential)
      (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
    intro t
    rw [hderiv]
    refine ((hg' t).const_mul 120).congr_deriv ?_
    have := hden t
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, fun t => ⟨?_, hP t, hD2 t, ?_⟩⟩
  · rw [hPdef]; simp
  · rw [hPdef]
    simp only
    rw [intervalIntegral.integral_symm]
    have hle : ∫ u in (0:ℝ)..1, -g u ≤ ∫ u in (0:ℝ)..1, (u ^ 2 - u ^ 3) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact (hgc.neg).intervalIntegrable 0 1
      · exact (by fun_prop : Continuous fun u : ℝ => u ^ 2 - u ^ 3).intervalIntegrable 0 1
      · intro u hu
        obtain ⟨h0, h1⟩ := hu
        simp only [hgdef]
        have hpos : 0 < 1 + u ^ 2 := by positivity
        rw [neg_div', div_le_iff₀ hpos]
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h1)) (sq_nonneg u)]
    have hpoly : ∫ u in (0:ℝ)..1, (u ^ 2 - u ^ 3) = 1 / 12 := by
      rw [intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable 0 1)
        ((continuous_pow 3).intervalIntegrable 0 1)]
      simp [integral_pow]
      norm_num
    rw [intervalIntegral.integral_neg] at hle
    linarith
  · rw [hderiv]; simp [hgdef]
  · rw [hderiv]; simp [hgdef]
  · rw [hPdef]
    simp only
    rcases le_or_gt 1 t with ht | ht
    · apply mul_nonneg (by norm_num)
      apply intervalIntegral.integral_nonneg ht
      intro u hu
      simp only [hgdef]
      have : 0 ≤ u - 1 := by linarith [hu.1]
      positivity
    · rw [intervalIntegral.integral_symm]
      have : ∫ u in t..1, g u ≤ 0 := by
        have h := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht.le
          (f := fun u => -g u) (fun u hu => by
            simp only [hgdef]
            have hpos : 0 < 1 + u ^ 2 := by positivity
            have : u - 1 ≤ 0 := by linarith [hu.2]
            rw [neg_nonneg]
            apply div_nonpos_of_nonpos_of_nonneg _ hpos.le
            nlinarith [sq_nonneg u])
        rw [intervalIntegral.integral_neg] at h
        linarith
      nlinarith
  · rw [(hD2 t).deriv]
    have hs : 0 < (1 + t ^ 2) ^ 2 := by positivity
    have hx1 : (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ hs]
      nlinarith [sq_nonneg (t - 1), sq_nonneg t, sq_nonneg (t ^ 2)]
    have hx2 : -2 ≤ (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 := by
      rw [le_div_iff₀ hs]
      nlinarith [sq_nonneg (t + 1/3), sq_nonneg t, sq_nonneg (t ^ 2)]
    rw [abs_le]
    constructor <;> nlinarith

