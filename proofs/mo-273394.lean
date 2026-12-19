import OMAStatements.S_mo_273394
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hφ β hβ hi
  set γ : Measure ℝ := gaussianReal 0 1 with hγ
  set g : ℝ → ℝ := fun x => x * φ (β * x) with hg
  have hmap : γ.map (fun x : ℝ => -x) = γ := by
    rw [hγ, gaussianReal_map_neg]; simp
  have hneg_int : Integrable (fun x => g (-x)) γ := by
    have : Integrable g (γ.map (fun x : ℝ => -x)) := by rw [hmap]; exact hi
    exact this.comp_measurable (by fun_prop)
  have hneg_eq : ∫ x, g (-x) ∂γ = ∫ x, g x ∂γ := by
    have h := integral_map (μ := γ) (φ := fun x : ℝ => -x) (f := g) (by fun_prop)
      (by rw [hmap]; exact hi.aestronglyMeasurable)
    rw [hmap] at h
    exact h.symm
  set h : ℝ → ℝ := fun x => g x + g (-x) with hh
  have hpos : ∀ x, x ≠ 0 → 0 < h x := by
    intro x hx
    simp only [hh, hg]
    rcases lt_or_gt_of_ne hx with hx | hx
    · have h1 := hφ (β * -x) (by nlinarith)
      have : -(β * -x) = β * x := by ring
      rw [this] at h1
      have : -x * φ (β * -x) = x * (-φ (β * -x)) := by ring
      rw [this, ← mul_add]
      exact mul_pos_of_neg_of_neg hx (by linarith)
    · have h1 := hφ (β * x) (by positivity)
      have : -(β * x) = β * -x := by ring
      rw [this] at h1
      have : -x * φ (β * -x) = x * (-φ (β * -x)) := by ring
      rw [this, ← mul_add]
      exact mul_pos hx (by linarith)
  have hnn : 0 ≤ᵐ[γ] h := by
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x = 0
    · simp [hh, hg, hx]
    · exact (hpos x hx).le
  have hint : Integrable h γ := hi.add hneg_int
  have h2 : ∫ x, h x ∂γ = 2 * ∫ x, g x ∂γ := by
    simp only [hh]
    rw [integral_add hi hneg_int, hneg_eq]; ring
  have hsupp : 0 < γ (Function.support h) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support h := fun x hx =>
      (hpos x (ne_of_gt hx)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [pos_iff_ne_zero]
    intro h0
    have := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := 1) one_ne_zero h0
    simp at this
  have := (integral_pos_iff_support_of_nonneg_ae hnn hint).2 hsupp
  linarith
