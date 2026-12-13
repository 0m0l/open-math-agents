import OMAStatements.S_arxiv_2606_09096
import Mathlib

namespace OMA.P_arxiv_2606_09096

open OMA.S_arxiv_2606_09096

theorem solution_main : type_of% @OMA.S_arxiv_2606_09096.main := by
  intro a n z ha
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hint : ∀ x : ℝ, intervalMode a n x * Complex.exp (Complex.I * z * x) =
      Complex.exp ((Complex.I * (z + (Real.pi : ℂ) * n / a)) * x) := by
    intro x
    unfold intervalMode
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [hint]
  split_ifs with h
  · rw [h]
    simp
    ring
  · have hc : Complex.I * (z + (Real.pi : ℂ) * n / a) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero h
    rw [integral_exp_mul_complex hc]
    have e1 : Complex.I * (z + (Real.pi : ℂ) * n / a) * (a : ℂ) =
        ((a : ℂ) * z + n * (Real.pi : ℂ)) * Complex.I := by
      field_simp
    have e2 : Complex.I * (z + (Real.pi : ℂ) * n / a) * ((-a : ℝ) : ℂ) =
        -(((a : ℂ) * z + n * (Real.pi : ℂ)) * Complex.I) := by
      push_cast
      field_simp
    rw [e1, e2, Complex.sin]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring

end OMA.P_arxiv_2606_09096

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main :=
  OMA.P_arxiv_2606_09096.solution_main
