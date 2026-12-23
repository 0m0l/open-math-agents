import OMAStatements.S_mo_461857
import Mathlib

namespace P11j0Y461857
open OMA.S_mo_461857
open Polynomial

open Polynomial
noncomputable def H4 : Polynomial ℝ := X ^ 4 - C 6 * X ^ 2 + C 3
noncomputable def H2 : Polynomial ℝ := X ^ 2 - C 1
noncomputable def F (t : ℝ) : Polynomial ℝ :=
  C (Real.exp (-16 * t)) * H4 + C (6 * Real.exp (-4 * t)) * H2 + C 3

theorem evalF (s x : ℝ) : (F s).eval x =
    Real.exp (-16 * s) * (x ^ 4 - 6 * x ^ 2 + 3) + 6 * Real.exp (-4 * s) * (x ^ 2 - 1) + 3 := by
  simp [F, H4, H2]

theorem evalLL (t x : ℝ) : (operator (operator (F t))).eval x =
    16 * Real.exp (-16 * t) * (x ^ 4 - 6 * x ^ 2 + 3) + 24 * Real.exp (-4 * t) * (x ^ 2 - 1) := by
  simp [operator, F, H4, H2]
  ring

theorem mainP :
    ∃ F : ℝ → Polynomial ℝ,
      (∀ t, (F t).natDegree ≤ 4) ∧
      (∀ x : ℝ, 0 ≤ (F 0).eval x) ∧
      (∀ t x : ℝ, HasDerivAt (fun s => (F s).eval x)
        (-(operator (operator (F t))).eval x) t) ∧
      ∃ t x : ℝ, 0 < t ∧ (F t).eval x < 0 := by
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro t
    unfold F H4 H2
    compute_degree!
  · intro x
    rw [evalF]
    simp only [mul_zero, Real.exp_zero]
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]
  · intro t x
    have hf : (fun s => (F s).eval x) = fun s =>
        Real.exp (-16 * s) * (x ^ 4 - 6 * x ^ 2 + 3) + 6 * Real.exp (-4 * s) * (x ^ 2 - 1) + 3 := by
      funext s; exact evalF s x
    rw [hf, evalLL]
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-16 * s)) (Real.exp (-16 * t) * (-16)) t := by
      have := ((hasDerivAt_id t).const_mul (-16)).exp
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-4 * s)) (Real.exp (-4 * t) * (-4)) t := by
      have := ((hasDerivAt_id t).const_mul (-4)).exp
      simpa using this
    have := ((h1.mul_const (x ^ 4 - 6 * x ^ 2 + 3)).add ((h2.const_mul 6).mul_const (x ^ 2 - 1))).add_const 3
    refine this.congr_deriv ?_
    ring
  · set t := Real.log (10 / 9) / 4 with ht
    have htpos : 0 < t := by
      have : 0 < Real.log (10 / 9) := Real.log_pos (by norm_num)
      positivity
    have e4 : Real.exp (-4 * t) = 9 / 10 := by
      rw [ht, show -4 * (Real.log (10 / 9) / 4) = -Real.log (10 / 9) by ring, Real.exp_neg,
        Real.exp_log (by norm_num)]
      norm_num
    have e16 : Real.exp (-16 * t) = (9 / 10) ^ 4 := by
      rw [← e4, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine ⟨t, 0, htpos, ?_⟩
    rw [evalF, e4, e16]
    norm_num

end P11j0Y461857

theorem OMA.solution : type_of% @OMA.S_mo_461857.main := P11j0Y461857.mainP
