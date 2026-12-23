import OMAStatements.S_mo_381331
import Mathlib

open OMA.S_mo_381331 in
theorem OMA.solution : type_of% @OMA.S_mo_381331.main := by
  -- a root of sin r + r cos r on (π/2, π)
  have hcont : ContinuousOn (fun r : ℝ => Real.sin r + r * Real.cos r) (Set.Icc (Real.pi / 2) Real.pi) := by
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Ioo ((fun r : ℝ => Real.sin r + r * Real.cos r) Real.pi)
      ((fun r : ℝ => Real.sin r + r * Real.cos r) (Real.pi / 2)) := by
    simp only [Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
    constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨r0, ⟨hr1, hr2⟩, hroot⟩ :=
    intermediate_value_Ioo' (by linarith [Real.pi_pos]) hcont hmem
  simp only at hroot
  set S := Real.sin r0 with hSdef
  set C := Real.cos r0 with hCdef
  have hr0 : 0 < r0 := by linarith [Real.pi_pos]
  have hS : 0 < S := Real.sin_pos_of_pos_of_lt_pi hr0 hr2
  have hden : r0 + S * C = r0 * S ^ 2 := by
    have h1 : S = -(r0 * C) := by linarith
    have h2 : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq r0
    rw [h1] at h2 ⊢
    nlinarith
  have hdenpos : 0 < r0 + S * C := by rw [hden]; positivity
  set ω := S / (r0 + S * C) with hω
  have hωpos : 0 < ω := div_pos hS hdenpos
  refine ⟨fun t => (r0 * Real.cos (ω * t), r0 * Real.sin (ω * t), 0), 2 * Real.pi / ω,
    by positivity, ?_, ?_, ?_⟩
  · intro t
    have hr : Real.sqrt ((r0 * Real.cos (ω * t)) ^ 2 + (r0 * Real.sin (ω * t)) ^ 2) = r0 := by
      have : (r0 * Real.cos (ω * t)) ^ 2 + (r0 * Real.sin (ω * t)) ^ 2 = r0 ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq (ω * t)]
      rw [this, Real.sqrt_sq hr0.le]
    have hR : R (r0 * Real.cos (ω * t), r0 * Real.sin (ω * t), 0) =
        (-(r0 * Real.sin (ω * t)) * ω, r0 * Real.cos (ω * t) * ω, 0) := by
      simp only [R, hr, hr0.ne', if_false, ← hSdef, ← hCdef]
      have hz : S + r0 * C = 0 := hroot
      rw [hz, zero_div, hω]
      ext <;> simp <;> ring
    rw [hR]
    have hc : HasDerivAt (fun t => r0 * Real.cos (ω * t)) (-(r0 * Real.sin (ω * t)) * ω) t := by
      have := ((hasDerivAt_id t).const_mul ω).cos.const_mul r0
      refine this.congr_deriv ?_
      simp
      ring
    have hs : HasDerivAt (fun t => r0 * Real.sin (ω * t)) (r0 * Real.cos (ω * t) * ω) t := by
      have := ((hasDerivAt_id t).const_mul ω).sin.const_mul r0
      refine this.congr_deriv ?_
      simp
      ring
    exact hc.prodMk (hs.prodMk (hasDerivAt_const t (0 : ℝ)))
  · intro t
    have : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp
    simp only [this, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · refine ⟨Real.pi / ω, ?_⟩
    have : ω * (Real.pi / ω) = Real.pi := by field_simp
    simp only [this, Real.cos_pi, mul_zero, Real.cos_zero, ne_eq, Prod.mk.injEq, not_and]
    intro h
    linarith
