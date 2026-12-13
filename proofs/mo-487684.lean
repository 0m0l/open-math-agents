import OMAStatements.S_mo_487684

open OMA.S_mo_487684
open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_487684.main := by
  intro M E F G _ μ _ _ _ T hmass
  constructor
  · intro ω C hC hω hbounded
    have cutoff (χ : ℕ → M → ℝ) (hm : ∀ n, Measurable (χ n))
        (hb : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
        (ht : ∀ x, Tendsto (fun n => χ n x) atTop (nhds 1)) :
        Tendsto (fun n => T (fun x => χ n x • ω x)) atTop (nhds (T ω)) := by
      let err (n : ℕ) (x : M) := ‖χ n x - 1‖ * ‖ω x‖
      have hi : Tendsto (fun n => ∫ x, err n x ∂μ) atTop (nhds 0) := by
        have hd := tendsto_integral_of_dominated_convergence (μ := μ)
          (F := err) (f := fun _ => (0 : ℝ)) (fun _ => C)
          (fun n => ((hm n).aestronglyMeasurable.sub aestronglyMeasurable_const).norm.mul hω)
          (integrable_const C)
          (fun n => Eventually.of_forall fun x => by
            have hχ : ‖χ n x - 1‖ ≤ 1 := by
              rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hb n x).2)]
              linarith [(hb n x).1]
            calc
              ‖err n x‖ = err n x := Real.norm_of_nonneg
                (mul_nonneg (norm_nonneg (χ n x - 1)) (norm_nonneg (ω x)))
              _ ≤ 1 * ‖ω x‖ := mul_le_mul_of_nonneg_right hχ (norm_nonneg _)
              _ ≤ C := by simpa only [one_mul] using hbounded x)
          (Eventually.of_forall fun x => by
            simpa only [sub_self, norm_zero, zero_mul] using
              ((ht x).sub_const 1).norm.mul_const ‖ω x‖)
        simpa only [integral_zero] using hd
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hi
      rw [Real.dist_eq, ← map_sub]
      have heq : (fun x => χ n x • ω x) - ω =
          (fun x => (χ n x - 1) • ω x) := by
        funext x
        simp only [Pi.sub_apply, sub_smul, one_smul]
      rw [heq]
      simpa only [norm_smul, err] using hmass (fun x => (χ n x - 1) • ω x)
    intro χ₁ χ₂ hm₁ hb₁ ht₁ hm₂ hb₂ ht₂
    have h₁ := cutoff χ₁ hm₁ hb₁ ht₁
    have h₂ := cutoff χ₂ hm₂ hb₂ ht₂
    exact ⟨h₁, by simpa only [sub_self] using h₁.sub h₂⟩
  · intro S_int d d_prev hcycle hdd
    exact ⟨hcycle, fun η => by rw [hdd η, map_zero]⟩
