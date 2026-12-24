import OMAStatements.S_mo_199789
import Mathlib

/-!
Evaluation at the all-ones vector detects the sum of squares.
Permutations reindex it and sign changes preserve every summand.
The quotient kills this nonzero element.
-/

open OMA.S_mo_199789 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_199789.main := by
  intro n hn
  have hnz : firstPontryagin n ≠ 0 := by
    intro h
    have he := congrArg (eval (fun _ : Fin n => (1 : ℝ))) h
    simp [firstPontryagin] at he
    omega
  have hz : eval (fun _ : Fin n => (0 : ℝ)) (firstPontryagin n) = 0 := by
    simp [firstPontryagin]
  have hi : isHyperoctahedralInvariant n (firstPontryagin n) := by
    constructor
    · intro σ
      simp only [firstPontryagin, map_sum, map_pow, rename_X]
      exact Equiv.sum_comp σ (fun i => (X i : MvPolynomial (Fin n) ℝ) ^ 2)
    · intro ε hε
      simp only [firstPontryagin, map_sum, map_pow, aeval_X, mul_pow]
      apply Finset.sum_congr rfl
      intro i _
      rw [← map_pow C, hε, map_one, one_mul]
  refine ⟨hnz, hz, hi, ?_⟩
  intro S hS hinj
  apply hnz
  apply hinj
  rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (hS _ hi hz)
