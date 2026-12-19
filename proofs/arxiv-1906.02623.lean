import OMAStatements.S_arxiv_1906_02623
import Mathlib

namespace OMA.W267

theorem key (i j : ℕ) :
    (i + 1 + j).choose (i + 1) = ∑ k ∈ Finset.range (i + 1), i.choose k * (j + 1).choose (k + 1) := by
  have h := Nat.add_choose_eq i (j + 1) (i + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => i.choose a * (j + 1).choose b),
    Finset.sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero] at h
  have e : i + 1 + j = i + (j + 1) := by ring
  rw [e, h, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < i + 1 := Finset.mem_range.mp hk
  have h1 : i + 1 - 1 - k = i - k := by omega
  have h2 : i + 1 - (i - k) = k + 1 := by omega
  rw [h1, h2, Nat.choose_symm (by omega)]

theorem key2 (n : ℕ) (i j : Fin n) :
    (((i : ℕ) + 1 + (j : ℕ)).choose ((i : ℕ) + 1) : ℤ) =
      ∑ k : Fin n, ((i : ℕ).choose (k : ℕ) : ℤ) * (((j : ℕ) + 1).choose ((k : ℕ) + 1) : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((i : ℕ).choose k : ℤ) * (((j : ℕ) + 1).choose (k + 1) : ℤ)) n,
    key]
  push_cast
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    have := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k _ hk
    have : (i : ℕ) < k := by
      by_contra hc
      exact hk (Finset.mem_range.mpr (by omega))
    rw [Nat.choose_eq_zero_of_lt this]
    simp

end OMA.W267

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n _
  have hfac : OMA.S_arxiv_1906_02623.binomMatrix n =
      (Matrix.of fun i k : Fin n => (((i : ℕ)).choose (k : ℕ) : ℤ)) *
      (Matrix.of fun k j : Fin n => ((((j : ℕ) + 1).choose ((k : ℕ) + 1) : ℕ) : ℤ)) := by
    ext i j
    simp only [OMA.S_arxiv_1906_02623.binomMatrix, Matrix.mul_apply, Matrix.of_apply]
    exact OMA.W267.key2 n i j
  rw [hfac, Matrix.det_mul, Matrix.det_of_isLowerTriangular, Matrix.det_of_isUpperTriangular]
  · simp
  · intro i j hij
    simp only [Matrix.of_apply]
    have h0 : (j : ℕ) < (i : ℕ) := hij
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · intro i j hij
    simp only [Matrix.of_apply]
    have h0 : (i : ℕ) < (j : ℕ) := hij
    rw [Nat.choose_eq_zero_of_lt h0]
    simp
