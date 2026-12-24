import OMAStatements.S_mo_344465
-- Upstream: lefttosolve statements/mo-344465.lean (declaration OMA.S_mo_344465.main)
-- Credit: @TataSatyaPratheek
-- Idea: product-to-sum identities reduce everything to ∫₀^{2π} cos(kx), sin(kx), e^{ikx} for integer k,
-- computed via the fundamental theorem of calculus (Mathlib's integral_cos/integral_sin/integral_exp_mul_complex).

namespace OMA.Fourier344465

open Real

lemma icos (k : ℤ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * x) = if k = 0 then 2 * π else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk, intervalIntegral.integral_comp_mul_left (fun x => Real.cos x)
      (Int.cast_ne_zero.mpr hk), integral_cos]
    have hs : Real.sin ((k : ℝ) * (2 * π)) = 0 := by
      rw [show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi _
    simp [hs]

lemma isin (k : ℤ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * x) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x)
      (Int.cast_ne_zero.mpr hk), integral_sin]
    have hc : Real.cos ((k : ℝ) * (2 * π)) = 1 := Real.cos_int_mul_two_pi k
    simp [hc]

lemma iexp (k : ℤ) :
    ∫ x in (0 : ℝ)..(2 * π), Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [if_neg hk, integral_exp_mul_complex hc]
    have he : Complex.exp ((k : ℂ) * Complex.I * (2 * (π : ℂ))) = 1 := by
      rw [show (k : ℂ) * Complex.I * (2 * (π : ℂ)) = k * (2 * π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [he]

lemma ii (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f MeasureTheory.volume 0 (2 * π) :=
  hf.intervalIntegrable _ _

end OMA.Fourier344465

open OMA.S_mo_344465 OMA.Fourier344465 in
theorem OMA.solution : type_of% @OMA.S_mo_344465.main := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpr : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · intro m n
    have h : ∀ x : ℝ, Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) =
        Complex.exp (((m - n : ℤ) : ℂ) * Complex.I * (x : ℂ)) := by
      intro x
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
      push_cast
      ring
    simp_rw [h]
    rw [iexp]
    by_cases hmn : m = n
    · rw [if_pos (by omega), if_pos hmn]
      field_simp
    · rw [if_neg (by omega), if_neg hmn]
      simp
  · intro m n hm hn
    have hc : ∀ x : ℝ, Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) =
        1 / 2 * Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * x) +
          1 / 2 * Real.cos ((((m : ℤ) + n : ℤ) : ℝ) * x) := by
      intro x
      push_cast
      rw [show ((m : ℝ) - n) * x = m * x - n * x by ring,
        show ((m : ℝ) + n) * x = m * x + n * x by ring, Real.cos_sub, Real.cos_add]
      ring
    have hs : ∀ x : ℝ, Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
        1 / 2 * Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * x) -
          1 / 2 * Real.cos ((((m : ℤ) + n : ℤ) : ℝ) * x) := by
      intro x
      push_cast
      rw [show ((m : ℝ) - n) * x = m * x - n * x by ring,
        show ((m : ℝ) + n) * x = m * x + n * x by ring, Real.cos_sub, Real.cos_add]
      ring
    have hcs : ∀ x : ℝ, Real.cos ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
        1 / 2 * Real.sin ((((m : ℤ) + n : ℤ) : ℝ) * x) -
          1 / 2 * Real.sin ((((m : ℤ) - n : ℤ) : ℝ) * x) := by
      intro x
      push_cast
      rw [show ((m : ℝ) - n) * x = m * x - n * x by ring,
        show ((m : ℝ) + n) * x = m * x + n * x by ring, Real.sin_sub, Real.sin_add]
      ring
    have hpos : ((m : ℤ) + n : ℤ) ≠ 0 := by omega
    simp_rw [hc, hs, hcs]
    rw [intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop))]
    simp only [intervalIntegral.integral_const_mul, icos, isin, if_neg hpos]
    by_cases hmn : m = n
    · rw [if_pos (by omega : (m : ℤ) - n = 0), if_pos hmn]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
    · rw [if_neg (by omega : ¬ ((m : ℤ) - n = 0)), if_neg hmn]
      refine ⟨?_, ?_, ?_⟩ <;> simp
