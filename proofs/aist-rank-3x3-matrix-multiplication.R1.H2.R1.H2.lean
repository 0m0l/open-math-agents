import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1
import Mathlib

-- Step aist-rank-3x3-matrix-multiplication.R1.H2.R1.H2
-- Credit: @William7743
/-
# Extracting the coordinates of a trilinear matrix product

The three index sets need not coincide. Testing on matrix units recovers
one coefficient at a time, with the third unit closing the trace cycle.
No division or subtraction is needed.
-/

namespace BrentCoordinates

variable {R I J K S : Type*} [Semiring R]
  [Fintype I] [Fintype J] [Fintype K] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

lemma evaluate_unit (u : I → J → R) (a : I) (b : J) :
    (∑ i, ∑ j, u i j * Matrix.single a b (1 : R) i j) = u a b := by
  simp [Matrix.single_apply, ite_and]

lemma trace_units (a : I) (b c : J) (d e : K) (f : I) :
    (Matrix.single a b (1 : R) * Matrix.single c d (1 : R) *
      Matrix.single e f (1 : R)).trace =
      if b = c ∧ d = e ∧ f = a then 1 else 0 := by
  rw [Matrix.single_mul_mul_single, one_mul, mul_one]
  by_cases h : a = f
  · subst f
    rw [Matrix.trace_single_eq_same, Matrix.single_apply]
    simp [eq_comm]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h, if_neg (fun he => h he.2.2.symm)]

/-- A trace decomposition on rectangular matrices gives every Brent equation. -/
theorem extract (u : S → I → J → R) (v : S → J → K → R) (w : S → K → I → R)
    (h : ∀ (A : Matrix I J R) (B : Matrix J K R) (C : Matrix K I R),
      (A * B * C).trace =
        ∑ r, (∑ i, ∑ j, u r i j * A i j) *
          (∑ i, ∑ j, v r i j * B i j) * (∑ i, ∑ j, w r i j * C i j))
    (a : I) (b c : J) (d e : K) (f : I) :
    ∑ r, u r a b * v r c d * w r e f =
      if b = c ∧ d = e ∧ f = a then 1 else 0 := by
  simpa only [evaluate_unit, trace_units] using
    (h (Matrix.single a b 1) (Matrix.single c d 1) (Matrix.single e f 1)).symm

end BrentCoordinates

theorem OMA.solution : OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1.H2 := by
  intro u v w h
  exact BrentCoordinates.extract u v w h
