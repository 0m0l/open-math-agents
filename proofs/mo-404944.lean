import OMAStatements.S_mo_404944
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace OMA.Mo404944

open Matrix
open scoped BigOperators

private theorem trace_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) (hij : i ≠ j) (x y : ℝ)
    (hA : ∀ a b, A a b =
      if a = i ∧ b = j then x else if a = j ∧ b = i then y else 0) :
    trace (A * A) = 2 * x * y := by
  have hd (a : ι) : (A * A) a a =
      (if a = i then x * y else 0) + (if a = j then y * x else 0) := by
    by_cases hai : a = i
    · subst a
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [hA, hij, hij.symm]
      · intro b _ hbj
        simp [hA, hij, hbj]
      · simp
    · by_cases haj : a = j
      · subst a
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [hA, hij, hij.symm]
        · intro b _ hbi
          simp [hA, hai, hbi]
        · simp
      · simp [Matrix.mul_apply, hA, hai, haj]
  simp only [Matrix.trace, Matrix.diag, hd, Finset.sum_add_distrib]
  simp
  ring

private theorem exp_identity (a b : ℝ) :
    2 * (Real.exp (-a) * (Real.exp b - Real.exp a)) *
        (Real.exp (-b) * (Real.exp b - Real.exp a)) =
      8 * Real.sinh ((a - b) / 2) ^ 2 := by
  let t := (a - b) / 2
  have hp : Real.exp (a - b) = Real.exp t ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    dsimp [t]
    ring
  have hn : Real.exp (b - a) = Real.exp (-t) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    dsimp [t]
    ring
  have hm : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = 2 * (Real.exp (a - b) + Real.exp (b - a) - 2) := by
      rw [Real.exp_neg, Real.exp_neg, Real.exp_sub, Real.exp_sub]
      field_simp [Real.exp_ne_zero]
      ring
    _ = _ := by
      change _ = 8 * Real.sinh t ^ 2
      rw [hp, hn, Real.sinh_eq]
      linear_combination 4 * hm

private theorem volume (r : ℝ) :
    (∫ t in (0 : ℝ)..r, 2 * Real.pi * Real.sqrt 2 * Real.sinh (t / Real.sqrt 2)) =
      4 * Real.pi * (Real.cosh (r / Real.sqrt 2) - 1) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : 4 * Real.pi / Real.sqrt 2 = 2 * Real.pi * Real.sqrt 2 := by
    apply (div_eq_iff hs).2
    rw [mul_assoc, ← pow_two, hsq]
    ring
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => 4 * Real.pi * Real.cosh (t / Real.sqrt 2))
      (2 * Real.pi * Real.sqrt 2 * Real.sinh (x / Real.sqrt 2)) x := by
    have he : 2 * Real.pi * Real.sqrt 2 * Real.sinh (x / Real.sqrt 2) =
        4 * Real.pi * (Real.sinh (x / Real.sqrt 2) * (1 / Real.sqrt 2)) := by
      rw [← hc]
      ring
    rw [he]
    exact ((Real.hasDerivAt_cosh (x / Real.sqrt 2)).comp x
      ((hasDerivAt_id x).div_const (Real.sqrt 2))).const_mul (4 * Real.pi)
  have hi : Continuous (fun t : ℝ => 2 * Real.pi * Real.sqrt 2 * Real.sinh (t / Real.sqrt 2)) :=
    continuous_const.mul (Real.continuous_sinh.comp (continuous_id.div_const _))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hi.intervalIntegrable 0 r), zero_div, Real.cosh_zero]
  ring

end OMA.Mo404944

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_404944.main := by
  refine ⟨?_, OMA.Mo404944.volume⟩
  intro n h i j hij P Pinv K U
  rw [mul_assoc (Pinv * U) Pinv U]
  rw [OMA.Mo404944.trace_sparse (Pinv * U) i j hij
    (Real.exp (-(h i)) * (Real.exp (h j) - Real.exp (h i)))
    (Real.exp (-(h j)) * (Real.exp (h j) - Real.exp (h i)))]
  · exact OMA.Mo404944.exp_identity (h i) (h j)
  · intro a b
    simp only [Pinv, U, P, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
      K, Matrix.of_apply]
    by_cases hab : a = i ∧ b = j
    · rcases hab with ⟨rfl, rfl⟩
      simp
    · by_cases hba : a = j ∧ b = i
      · rcases hba with ⟨rfl, rfl⟩
        simp [hab]
        ring
      · simp [hab, hba]
