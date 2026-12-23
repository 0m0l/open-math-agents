import OMAStatements.S_arxiv_2503_12231

open OMA.S_arxiv_2503_12231
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_12231.main := by
  intro φ c α₁ α₂ h_ode
  let F : ℝ → ℂ := fun x => ((c : ℂ) ^ 2 - α₁) * deriv φ x - α₂ / 3 * (deriv φ x) ^ 3
  have h_smooth : ContDiff ℝ ∞ (φ : ℝ → ℂ) := by simpa using φ.smooth ⊤
  have h_deriv_diff : Differentiable ℝ (deriv (φ : ℝ → ℂ)) :=
    ((contDiff_infty_iff_deriv.mp h_smooth).2).differentiable (by simp)
  have h_hasDeriv : ∀ x, HasDerivAt F 0 x := by
    intro x
    have hd := (h_deriv_diff x).hasDerivAt
    have hpow : HasDerivAt (fun y => (deriv (φ : ℝ → ℂ) y) ^ 3)
        (3 * (deriv (φ : ℝ → ℂ) x) ^ 2 * deriv (deriv (φ : ℝ → ℂ)) x) x := by
      have h3 := (hd.fun_mul hd).fun_mul hd
      have h3' : HasDerivAt (fun y => (deriv (φ : ℝ → ℂ) y) ^ 3) _ x :=
        h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by ring)
      exact h3'.congr_deriv (by ring)
    have hF : HasDerivAt F
        (((c : ℂ) ^ 2 - α₁) * deriv (deriv (φ : ℝ → ℂ)) x -
          α₂ / 3 * (3 * (deriv (φ : ℝ → ℂ) x) ^ 2 * deriv (deriv (φ : ℝ → ℂ)) x)) x := by
      simpa [F] using (hd.const_mul _).fun_sub (hpow.const_mul _)
    exact hF.congr_deriv (by have hx := h_ode x; ring_nf at hx ⊢; exact hx)
  have h_const : ∀ x y, F x = F y := fun x y =>
    is_const_of_deriv_eq_zero (fun z => (h_hasDeriv z).differentiableAt)
      (fun z => (h_hasDeriv z).deriv) x y
  have h_tendsto_deriv : Filter.Tendsto (deriv (φ : ℝ → ℂ)) Filter.atTop (nhds 0) := by
    obtain ⟨C, hC⟩ := φ.decay' 1 1
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 ((C + 1) / ε), fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hxC : (C + 1) / ε ≤ x := le_trans (le_max_right _ _) hx
    have hbound := hC x
    rw [pow_one, Real.norm_of_nonneg hxpos.le, norm_iteratedFDeriv_one,
      ← norm_deriv_eq_norm_fderiv] at hbound
    rw [dist_zero_right]
    have hle : ‖deriv (φ : ℝ → ℂ) x‖ ≤ C / x := (le_div_iff₀' hxpos).2 hbound
    calc ‖deriv (φ : ℝ → ℂ) x‖ ≤ C / x := hle
      _ < (C + 1) / x := by gcongr; linarith
      _ ≤ ε := (div_le_iff₀ hxpos).2 (by rw [div_le_iff₀ hε] at hxC; linarith)
  have h_tendsto_F : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h_eq : (0 : ℂ) = ((c : ℂ) ^ 2 - α₁) * 0 - α₂ / 3 * (0 : ℂ) ^ 3 := by ring
    rw [h_eq]
    exact (h_tendsto_deriv.const_mul _).sub ((h_tendsto_deriv.pow 3).const_mul _)
  intro x
  have h_const_t : Filter.Tendsto F Filter.atTop (nhds (F x)) :=
    tendsto_const_nhds.congr (fun y => h_const x y)
  exact tendsto_nhds_unique h_const_t h_tendsto_F
