import OMAStatements.S_arxiv_2609_02795
import Mathlib
namespace OMA.P2609

theorem H2_bounds (f : ℝ → ℝ) (hf : Continuous f) (a b σ : ℝ) (ha : 0 ≤ a)
    (hab : ∀ t, |t| ≤ |σ| → a ≤ f t ∧ f t ≤ b) :
    a / 2 * σ ^ 2 ≤ ∫ t in (0 : ℝ)..σ, t * f t ∧ ∫ t in (0 : ℝ)..σ, t * f t ≤ b / 2 * σ ^ 2 := by
  have hi1 : IntervalIntegrable (fun t => t * f t) MeasureTheory.volume 0 σ :=
    (continuous_id.mul hf).intervalIntegrable _ _
  have hia : ∀ c : ℝ, IntervalIntegrable (fun t => t * c) MeasureTheory.volume 0 σ :=
    fun c => (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hia' : ∀ c : ℝ, IntervalIntegrable (fun t => t * c) MeasureTheory.volume σ 0 :=
    fun c => (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hi1' : IntervalIntegrable (fun t => t * f t) MeasureTheory.volume σ 0 :=
    (continuous_id.mul hf).intervalIntegrable _ _
  have hval : ∀ c : ℝ, ∫ t in (0 : ℝ)..σ, t * c = c / 2 * σ ^ 2 := by
    intro c
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  have hval' : ∀ c : ℝ, ∫ t in σ..(0 : ℝ), t * c = -(c / 2 * σ ^ 2) := by
    intro c
    rw [intervalIntegral.integral_symm, hval]
  rcases le_or_gt 0 σ with hσ | hσ
  · constructor
    · rw [← hval a]
      apply intervalIntegral.integral_mono_on hσ (hia a) hi1
      intro t ht
      have := (hab t (by rw [abs_of_nonneg ht.1, abs_of_nonneg hσ]; exact ht.2)).1
      exact mul_le_mul_of_nonneg_left this ht.1
    · rw [← hval b]
      apply intervalIntegral.integral_mono_on hσ hi1 (hia b)
      intro t ht
      have := (hab t (by rw [abs_of_nonneg ht.1, abs_of_nonneg hσ]; exact ht.2)).2
      exact mul_le_mul_of_nonneg_left this ht.1
  · rw [intervalIntegral.integral_symm]
    have hbnd : ∀ t ∈ Set.Icc σ 0, |t| ≤ |σ| := by
      intro t ht
      rw [abs_of_nonpos ht.2, abs_of_neg hσ]; linarith [ht.1]
    constructor
    · have : ∫ t in σ..(0 : ℝ), t * f t ≤ ∫ t in σ..(0 : ℝ), t * a := by
        apply intervalIntegral.integral_mono_on hσ.le hi1' (hia' a)
        intro t ht
        exact mul_le_mul_of_nonpos_left (hab t (hbnd t ht)).1 ht.2
      rw [hval'] at this
      linarith
    · have : ∫ t in σ..(0 : ℝ), t * b ≤ ∫ t in σ..(0 : ℝ), t * f t := by
        apply intervalIntegral.integral_mono_on hσ.le (hia' b) hi1'
        intro t ht
        exact mul_le_mul_of_nonpos_left (hab t (hbnd t ht)).2 ht.2
      rw [hval'] at this
      linarith

end OMA.P2609

open OMA.P2609 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02795.main := by
  intro h hh _ h0
  have hc : Continuous h := hh.continuous
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuous_iff.1 hc (0, 0) (h (0, 0) / 2) (by linarith)
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, ?_⟩
  have hbox : ∀ ξ σ : ℝ, |ξ| ≤ min (δ / 2) 1 → |σ| ≤ min (δ / 2) 1 →
      h (0, 0) / 2 ≤ h (ξ, σ) ∧ h (ξ, σ) ≤ 2 * h (0, 0) := by
    intro ξ σ hξ hσ
    have hd : dist (ξ, σ) (0, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      have := min_le_left (δ / 2) 1
      apply max_lt <;> linarith
    have := hδh (ξ, σ) hd
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  intro ξ σ hξ hσ
  refine ⟨hbox ξ σ hξ hσ, ?_, ?_⟩
  · have hcont : Continuous (fun t => h (ξ, t)) := hc.comp (Continuous.prodMk_right ξ)
    unfold OMA.S_arxiv_2609_02795.H₁
    rw [intervalIntegral.integral_const_mul]
    have hn : ‖∫ t in (0 : ℝ)..σ, h (ξ, t)‖ ≤ 2 * h (0, 0) * |σ - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have ht' : |t| ≤ |σ| := by
        have a1 := abs_nonneg σ
        have a2 := le_abs_self σ
        have a3 := neg_abs_le σ
        rw [abs_le]
        rcases Set.mem_uIoc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have hb := hbox ξ t hξ (ht'.trans hσ)
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [hb.1])]
      exact hb.2
    rw [sub_zero, Real.norm_eq_abs] at hn
    calc ξ * ∫ t in (0 : ℝ)..σ, h (ξ, t) ≤ |ξ * ∫ t in (0 : ℝ)..σ, h (ξ, t)| := le_abs_self _
      _ = |ξ| * |∫ t in (0 : ℝ)..σ, h (ξ, t)| := abs_mul _ _
      _ ≤ |ξ| * (2 * h (0, 0) * |σ|) := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      _ = 2 * h (0, 0) * |ξ| * |σ| := by ring
  · have hcont : Continuous (fun t => h (ξ, t)) := hc.comp (Continuous.prodMk_right ξ)
    have := H2_bounds (fun t => h (ξ, t)) hcont (h (0, 0) / 2) (2 * h (0, 0)) σ (by linarith)
      (fun t ht => hbox ξ t hξ (ht.trans hσ))
    unfold OMA.S_arxiv_2609_02795.H₂
    constructor
    · linarith [this.1]
    · linarith [this.2]
