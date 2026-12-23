import OMAStatements.S_mo_427521
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_427521.main := by
  intro f hf N A
  set μ : ℕ → ℝ := fun m => ∫ x in Icc (0 : ℝ) 1, f x * x ^ m with hμ
  have hint : ∀ (m : ℕ), IntegrableOn (fun x : ℝ => f x * x ^ m) (Icc (0 : ℝ) 1) := fun m =>
    hf.mul_continuousOn (continuous_pow m).continuousOn isCompact_Icc
  have hA : ∀ (k n : ℕ), (∫ x in Icc (0 : ℝ) 1, f x * (x + (k : ℝ)) ^ n) =
      ∑ j ∈ Finset.range (n + 1), (k : ℝ) ^ j * ((n.choose j : ℝ) * μ (n - j)) := by
    intro k n
    have h1 : ∀ x : ℝ, f x * (x + (k : ℝ)) ^ n =
        ∑ j ∈ Finset.range (n + 1), (k : ℝ) ^ j * ((n.choose j : ℝ) * (f x * x ^ (n - j))) := by
      intro x
      rw [add_comm x, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [h1]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_const_mul]
    · intro j _
      exact ((hint (n - j)).const_mul _).const_mul _
  let T : Matrix (Fin N) (Fin N) ℝ := fun j n =>
    if j.val ≤ n.val then (n.val.choose j.val : ℝ) * μ (n.val - j.val) else 0
  have hAeq : A = (Matrix.vandermonde (fun i : Fin N => (i.val : ℝ))) * T := by
    ext k n
    simp only [A]
    rw [hA k.val n.val, Matrix.mul_apply]
    simp only [Matrix.vandermonde_apply, T]
    have key := Fin.sum_univ_eq_sum_range (fun j => (k.val : ℝ) ^ j *
      (if j ≤ n.val then (n.val.choose j : ℝ) * μ (n.val - j) else 0)) N
    rw [key]
    refine (Finset.sum_congr rfl fun j hj => ?_).trans
      (Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n.val + 1 ≤ N)) ?_)
    · rw [if_pos (by simpa [Nat.lt_succ_iff] using hj)]
    · intro j _ hj
      rw [if_neg (by simpa using hj)]
      simp
  have hT : T.BlockTriangular id := by
    intro i j hij
    simp only [T, id] at *
    rw [if_neg (by omega)]
  rw [hAeq, Matrix.det_mul, Matrix.det_vandermonde, Matrix.det_of_isUpperTriangular hT]
  have : ∀ i : Fin N, T i i = μ 0 := by
    intro i
    simp [T]
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h0 : μ 0 = ∫ x in Icc (0 : ℝ) 1, f x := by simp [hμ]
  rw [h0, mul_comm]
