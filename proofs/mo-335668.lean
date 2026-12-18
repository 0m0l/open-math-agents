import OMAStatements.S_mo_335668
import Mathlib

-- Problem: mo-335668
-- Upstream: https://mathoverflow.net/questions/335668
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_335668

theorem OMA.solution : type_of% @OMA.S_mo_335668.main := by
  intro L hL
  constructor
  · rintro ⟨r, φ⟩
    simp only [chart]
    constructor
    · positivity
    rw [Real.sq_sqrt (by positivity)]
    linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq φ
  have metric (r φ dr dφ : ℝ) :
      minkowski (fderiv ℝ (chart L) (r, φ) (dr, dφ)) =
        dr ^ 2 / (1 + r ^ 2 / L ^ 2) + r ^ 2 * dφ ^ 2 := by
    have hr := hasFDerivAt_fst (𝕜 := ℝ) (p := (r, φ))
    have hp := hasFDerivAt_snd (𝕜 := ℝ) (p := (r, φ))
    have hs : 0 < L ^ 2 + r ^ 2 := by positivity
    have ht := ((hr.pow 2).const_add (L ^ 2)).sqrt hs.ne'
    have hd := ht.prodMk ((hr.mul hp.cos).prodMk (hr.mul hp.sin))
    unfold chart
    erw [hd.fderiv]
    simp [minkowski, two_smul]
    rw [add_assoc]
    have spatial : (-(r * (Real.sin φ * dφ)) + Real.cos φ * dr) ^ 2 +
        (r * (Real.cos φ * dφ) + Real.sin φ * dr) ^ 2 = dr ^ 2 + r ^ 2 * dφ ^ 2 := by
      linear_combination (dr ^ 2 + r ^ 2 * dφ ^ 2) * Real.sin_sq_add_cos_sq φ
    rw [spatial, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hs.le]
    field_simp
    ring
  refine ⟨metric, ?_⟩
  intro r φ dr dφ hr hn
  rw [metric]
  by_cases h : dr = 0
  · have : dφ ≠ 0 := fun he => hn (by rw [h, he])
    positivity
  · positivity
