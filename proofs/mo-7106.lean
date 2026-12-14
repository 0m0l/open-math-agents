import OMAStatements.S_mo_7106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_7106.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact ⟨_, ((Complex.hasStrictDerivAt_exp x).hasStrictFDerivAt_equiv
      (Complex.exp_ne_zero x)).mem_toOpenPartialHomeomorph_source, by simp⟩
  · intro w
    refine ⟨{z | z * Complex.exp (-w) ∈ Complex.slitPlane},
      fun z => Complex.log (z * Complex.exp (-w)) + w, ?_, ?_, ?_, ?_, ?_⟩
    · exact Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)
    · show Complex.exp w * Complex.exp (-w) ∈ Complex.slitPlane
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      exact Complex.one_mem_slitPlane
    · show Complex.log (Complex.exp w * Complex.exp (-w)) + w = w
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, Complex.log_one, zero_add]
    · intro z hz
      have hz' : z * Complex.exp (-w) ≠ 0 := Complex.slitPlane_ne_zero hz
      show Complex.exp (Complex.log (z * Complex.exp (-w)) + w) = z
      rw [Complex.exp_add, Complex.exp_log hz', mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, mul_one]
    · intro z hz
      have hz' : z * Complex.exp (-w) ≠ 0 := Complex.slitPlane_ne_zero hz
      have hz0 : z ≠ 0 := left_ne_zero_of_mul hz'
      have he : Complex.exp (-w) ≠ 0 := Complex.exp_ne_zero _
      have hval : (1 * Complex.exp (-w)) / (z * Complex.exp (-w)) = z⁻¹ := by
        rw [one_mul, mul_comm, ← div_div, div_self he, one_div]
      have hd : HasDerivAt (fun z => Complex.log (z * Complex.exp (-w)) + w) z⁻¹ z := by
        have h1 : HasDerivAt (fun t : ℂ => t * Complex.exp (-w)) (1 * Complex.exp (-w)) z :=
          (hasDerivAt_id z).mul_const _
        have h2 := (h1.clog hz).add_const w
        rw [hval] at h2
        exact h2
      refine ⟨hd, ?_⟩
      rw [hd.deriv]
      exact mul_inv_cancel₀ hz0
  · intro w
    refine ⟨w + 2 * (Real.pi : ℂ) * Complex.I, ?_, ?_⟩
    · intro h
      exact Complex.two_pi_I_ne_zero (add_eq_left.mp h)
    · rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
