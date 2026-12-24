import OMAStatements.S_arxiv_2108_13413
import Mathlib

open Real in
lemma OMA.P2108.cos_two_pi_div_five : Real.cos (2 * π / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination h5 / 8

lemma OMA.P2108.key (e : ℂ) (he : e = Complex.exp (2 * Real.pi * Complex.I / 5)) :
    e ^ 4 + e ^ 3 + e ^ 2 + e + 1 = 0 ∧
      (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) = e + e ^ 4 + 1 := by
  have hp : IsPrimitiveRoot e 5 := by
    have := Complex.isPrimitiveRoot_exp 5 (by norm_num)
    rw [he]; simpa using this
  have hs := hp.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at hs
  have hc : e ^ 4 + e ^ 3 + e ^ 2 + e + 1 = 0 := by linear_combination hs
  refine ⟨hc, ?_⟩
  have h5 : e ^ 5 = 1 := hp.pow_eq_one
  have hne : e ≠ 0 := hp.ne_zero (by norm_num)
  have hinv : e ^ 4 = Complex.exp (-(2 * Real.pi * Complex.I / 5)) := by
    rw [Complex.exp_neg, ← he]
    field_simp
    linear_combination h5
  have hcos : e + e ^ 4 = 2 * Complex.cos (2 * Real.pi / 5) := by
    rw [Complex.cos, hinv, he]
    ring_nf
  have hcr : Complex.cos (2 * Real.pi / 5) = ((Real.sqrt 5 - 1) / 4 : ℝ) := by
    rw [← OMA.P2108.cos_two_pi_div_five, Complex.ofReal_cos]
    push_cast; ring_nf
  rw [hcos, hcr]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13413.main := by
  intro r e φ
  obtain ⟨hc, hφ⟩ := OMA.P2108.key e rfl
  have hφ' : φ = e + e ^ 4 + 1 := hφ
  rw [hφ']
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (e^15*r^2 - e^14*r^2 + 3*e^12*r^2 - e^11*r - 2*e^10*r^2 + e^10*r + 2*e^9*r^2 + 3*e^8*r^2 - 2*e^8*r - e^8 + e^7 - 2*e^6*r^2 + e^6*r + e^5*r^2 - 2*e^5 + 2*e^4*r^2 - 2*e^4*r - e^4 + e^3 - e^2*r^2 + e^2*r - e^2 - e*r - 2*e - r - 1) * hc
  · linear_combination (-e^16*r + e^15*r - e^13*r^2 - 3*e^13*r + e^12*r^2 + e^12 + 2*e^11*r - e^11 - 2*e^10*r^2 - 2*e^10*r + e^9*r^2 - 3*e^9*r + 2*e^9 - e^8 + 2*e^7*r + e^6*r^2 - 2*e^6*r - 2*e^5*r^2 - 4*e^5*r - e^5 + e^4*r^2 + e^4*r + 2*e^4 + e^3*r^2 - e^3 - e^2*r^2 - 3*e^2*r - e^2 - e*r^2 - e*r + e + r + 1) * hc
  · linear_combination (-e^12*r + e^11*r - e^10*r^2 - e^10*r + 2*e^9*r^2 - 2*e^9*r - 2*e^8*r^2 - e^7*r^2 - e^7*r + 2*e^6*r^2 - e^6*r + e^6 - e^5*r^2 - 4*e^5*r - 2*e^5 - e^4*r^2 + 2*e^4 + e^3 - 2*e^2*r - 2*e^2 - 2*e*r + e + r + 1) * hc
  · linear_combination (e^16*r^2 - e^15*r^2 + 3*e^13*r^2 - e^12*r - 2*e^11*r^2 + e^11*r + 2*e^10*r^2 + 3*e^9*r^2 - 2*e^9*r - e^8 - 2*e^7*r^2 + e^7*r + e^7 + e^6*r^2 + 2*e^5*r^2 - e^5*r - 2*e^5 - 2*e^4*r - e^4 - e^3*r^2 + 2*e^3*r + e^3 - e^2 - e*r - 2*e - r - 1) * hc
