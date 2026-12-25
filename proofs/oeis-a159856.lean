import OMAStatements.S_oeis_a159856

-- The alternating signs follow the merged proof, also indexed by the LTS wiki.
-- https://github.com/lefttosolve2/open-math-agents/blob/63d5cb3dbc0a9843f5bdbebe18a7606981c43791/proofs/oeis-a159856.lean
-- Induct on the row with an arbitrary upper limit m ≥ n. After shifting the
-- sum, both previous-row sums are instances of the same induction hypothesis.
open OMA.S_oeis_a159856 Finset

private lemma total (n m : ℕ) (hm : n ≤ m) :
    4 * (∑ k ∈ range (m+1), (-1 : ℤ)^k * T n k) = 3^(n+1) + 2*n + 1 := by
  induction n generalizing m with
  | zero => simp [sum_range_succ', T]
  | succ n ih =>
    obtain _ | m := m
    · omega
    have a := ih (m+1) (by omega)
    have b := ih m (by omega)
    have s (k : ℕ) : (-1 : ℤ)^(k+1) * T (n+1) (k+1) =
        2 * ((-1)^(k+1) * T n (k+1)) + (-1)^k * T n k := by
      rw [T, pow_succ]
      ring
    rw [sum_range_succ' _ (m+1)] at a ⊢
    simp only [s, sum_add_distrib, ← mul_sum]
    simp only [T, pow_zero, one_mul, Nat.cast_succ] at a ⊢
    linear_combination 2*a + b

private lemma sign : ∀ n k : ℕ, 0 ≤ (-1 : ℤ)^k * T n k
  | n, 0 => by simp [T]; omega
  | 0, k+1 => by simp [T]
  | n+1, k+1 => by
    have h := sign n (k+1)
    rw [T, pow_succ] at *
    linarith [sign n k]

theorem OMA.solution : type_of% @OMA.S_oeis_a159856.main := by
  intro n
  have h (k : ℕ) : |T n k| = (-1 : ℤ)^k * T n k := by
    rw [← abs_of_nonneg (sign n k)]
    simp
  simp_rw [h]
  rw [eq_div_iff (by norm_num), mul_comm]
  exact_mod_cast total n n le_rfl
