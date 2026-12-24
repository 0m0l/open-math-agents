import OMAStatements.S_arxiv_2303_14266
import Mathlib

/-!
Write `k = j + 1`, `n N = M + 1` and `x = n r - 1`, so that `n r - k = x - j` and
`n (r - N) = x - M`. Multiplying both sides by `M!` turns each binomial coefficient into a
falling factorial (`Ring.descPochhammer_eq_factorial_smul_choose`), and both sides become the
falling factorial of length `j + M` at `x` by `descPochhammer_mul`, taken in the two orders.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14266.main := by
  intro n N k r hn hN hk _hr
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, n * N = M + 1 := ⟨n * N - 1, by have := Nat.mul_pos hn hN; omega⟩
  have hmul : ∀ (a b : ℕ) (y : ℤ), (descPochhammer ℤ a).smeval y *
      (descPochhammer ℤ b).smeval (y - a) = (descPochhammer ℤ (a + b)).smeval y := by
    intro a b y
    simp only [← eval_eq_smeval]
    rw [← descPochhammer_mul, eval_mul, eval_comp, eval_sub, eval_X, eval_natCast]
  have hC : ∀ y : ℤ, (M.factorial : ℤ) * Ring.choose y M = (descPochhammer ℤ M).smeval y := by
    intro y
    rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  have e1 : (n : ℤ) * r - ((j + 1 : ℕ) : ℤ) = (n : ℤ) * r - 1 - j := by
    push_cast
    ring
  have h' : (n : ℤ) * N = M + 1 := by exact_mod_cast hM
  have e2 : (n : ℤ) * (r - (N : ℤ)) = (n : ℤ) * r - 1 - M := by
    linear_combination -h'
  simp only [hM, Nat.add_sub_cancel]
  rw [e1, e2]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M) : (M.factorial : ℤ) ≠ 0)
  rw [mul_left_comm, hC, mul_left_comm, hC, hmul, mul_comm ((descPochhammer ℤ j).smeval _),
    hmul M j, Nat.add_comm j M]
