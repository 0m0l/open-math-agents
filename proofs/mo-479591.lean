import OMAStatements.S_mo_479591
import Mathlib

namespace OMA.P_mo_479591

noncomputable def cx (s : ℝ) : ℝ × ℝ := (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s))

theorem cx_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cx :=
  (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).prodMk
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

theorem cx_per (s : ℝ) : cx (s + 1) = cx s := by
  simp only [cx, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem cx_deriv (c s : ℝ) : deriv (fun t => cx (c * t)) s =
    (-(2 * Real.pi * c) * Real.sin (2 * Real.pi * (c * s)),
      2 * Real.pi * c * Real.cos (2 * Real.pi * (c * s))) := by
  have h1 : HasDerivAt (fun t => 2 * Real.pi * (c * t)) (2 * Real.pi * c) s := by
    simpa using ((hasDerivAt_id s).const_mul c).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun t => cx (c * t))
      (-Real.sin (2 * Real.pi * (c * s)) * (2 * Real.pi * c),
        Real.cos (2 * Real.pi * (c * s)) * (2 * Real.pi * c)) s := h1.cos.prodMk h1.sin
  rw [h2.deriv]
  exact Prod.ext (by ring) (by ring)

theorem integrand (c : ℝ) : ∀ s, (-(cx (c * s)).2 * (deriv (fun t => cx (c * t)) s).1 +
    (cx (c * s)).1 * (deriv (fun t => cx (c * t)) s).2) = 2 * Real.pi * c := by
  intro s
  rw [cx_deriv]
  simp only [cx]
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * (c * s))
  linear_combination (2 * Real.pi * c) * this

end OMA.P_mo_479591

open OMA.P_mo_479591 in
theorem OMA.solution : type_of% @OMA.S_mo_479591.main := by
  refine ⟨fun s => cx (1 * s), fun s => cx (2 * s), ?_, ?_, fun s => ?_, fun s => ?_, ?_,
    fun p => -p.2, fun p => p.1, contDiff_snd.neg, contDiff_fst, ?_⟩
  · exact cx_smooth.comp (contDiff_const.mul contDiff_id)
  · exact cx_smooth.comp (contDiff_const.mul contDiff_id)
  · simp only [one_mul, cx_per]
  · show cx (2 * (s + 1)) = cx (2 * s)
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, cx_per, cx_per]
  · ext p
    simp only [Set.mem_image, Set.mem_Icc, one_mul]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨t / 2, ⟨by linarith, by linarith⟩, by ring_nf⟩
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      by_cases ht : 2 * t ≤ 1
      · exact ⟨2 * t, ⟨by linarith, ht⟩, rfl⟩
      · refine ⟨2 * t - 1, ⟨by linarith, by linarith⟩, ?_⟩
        rw [← cx_per (2 * t - 1)]; ring_nf
  · have e1 := integrand 1
    have e2 := integrand 2
    simp only [e1, e2]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, mul_one]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    nlinarith [Real.pi_pos]
