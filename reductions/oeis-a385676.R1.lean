import OMAStatements.S_oeis_a385676
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Reduction oeis-a385676.R1 of A385676: for every n >= 2 with n != 5 there exists a prime
-- p <= 2*n^2 - n + 1 modulo which sigmaPoly n p = sum_{k=1..n} sigma(k) * X^(n-k) is irreducible.
-- Credit: @vmancier
-- Proves exact reductions for sigma(1..4), closes n = 2 (p = 2, degree 1), n = 3 (p = 3,
-- degree 2, no roots), and n = 4 (p = 2, degree 3, no roots), and splits the remaining range
-- into H1 (6 <= n <= 100) and H2 (100 < n).

namespace OMA.R_oeis_a385676_R1

open OMA.S_oeis_a385676 Polynomial

/-- Remaining cases 6 <= n <= 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 100 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (sigmaPoly n p)

/-- Remaining cases n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (sigmaPoly n p)

section Helpers

private theorem sigma_val_1 : ArithmeticFunction.sigma 1 1 = 1 := by
  rw [ArithmeticFunction.sigma_apply]; decide

private theorem sigma_val_2 : ArithmeticFunction.sigma 1 2 = 3 := by
  rw [ArithmeticFunction.sigma_apply]; decide

private theorem sigma_val_3 : ArithmeticFunction.sigma 1 3 = 4 := by
  rw [ArithmeticFunction.sigma_apply]; decide

private theorem sigma_val_4 : ArithmeticFunction.sigma 1 4 = 7 := by
  rw [ArithmeticFunction.sigma_apply]; decide

private theorem sigmaPoly_2_2 : sigmaPoly 2 2 = X + 1 := by
  unfold sigmaPoly
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  rw [sigma_val_1, sigma_val_2]
  simp only [Nat.cast_one, map_one, one_mul, show (2 - 1 : ℕ) = 1 by decide, pow_one,
    show (2 - 2 : ℕ) = 0 by decide, pow_zero, mul_one]
  rw [show ((3 : ℕ) : ZMod 2) = 1 by decide, map_one]

private theorem sigmaPoly_3_3 : sigmaPoly 3 3 = X ^ 2 + 1 := by
  unfold sigmaPoly
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [sigma_val_1, sigma_val_2, sigma_val_3]
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  have h4 : ((4 : ℕ) : ZMod 3) = 1 := by decide
  simp only [Nat.cast_one, map_one, one_mul, h3, map_zero, zero_mul, zero_add, h4,
    show (3 - 1 : ℕ) = 2 by decide, show (3 - 2 : ℕ) = 1 by decide,
    show (3 - 3 : ℕ) = 0 by decide, pow_zero, mul_one]

private theorem sigmaPoly_4_2 : sigmaPoly 4 2 = X ^ 3 + X ^ 2 + 1 := by
  unfold sigmaPoly
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [sigma_val_1, sigma_val_2, sigma_val_3, sigma_val_4]
  have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
  have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
  have h7 : ((7 : ℕ) : ZMod 2) = 1 := by decide
  simp only [Nat.cast_one, map_one, one_mul, h3, h4, map_zero, zero_mul, zero_add, h7,
    show (4 - 1 : ℕ) = 3 by decide, show (4 - 2 : ℕ) = 2 by decide,
    show (4 - 3 : ℕ) = 1 by decide, show (4 - 4 : ℕ) = 0 by decide, pow_zero, mul_one]
  ring

private theorem case_n2 :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * 2 ^ 2 - 2 + 1 ∧ Irreducible (sigmaPoly 2 p) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  rw [sigmaPoly_2_2]
  exact irreducible_of_degree_eq_one (by compute_degree!)

private theorem case_n3 :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * 3 ^ 2 - 3 + 1 ∧ Irreducible (sigmaPoly 3 p) := by
  have hno : ∀ r : ZMod 3, r ^ 2 + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  rw [sigmaPoly_3_3]
  have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) ?_
  intro r hr
  rw [IsRoot.def] at hr
  simp only [eval_add, eval_pow, eval_X, eval_one] at hr
  exact hno r hr

private theorem case_n4 :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * 4 ^ 2 - 4 + 1 ∧ Irreducible (sigmaPoly 4 p) := by
  have hno : ∀ r : ZMod 2, r ^ 3 + r ^ 2 + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  rw [sigmaPoly_4_2]
  have hdeg : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) ?_
  intro r hr
  rw [IsRoot.def] at hr
  simp only [eval_add, eval_pow, eval_X, eval_one] at hr
  exact hno r hr

private theorem small_cases (n : ℕ) (h1 : 1 ≤ n) (hne1 : n ≠ 1) (hne5 : n ≠ 5) (h5 : n ≤ 5) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (sigmaPoly n p) := by
  interval_cases n
  · exact absurd rfl hne1
  · exact case_n2
  · exact case_n3
  · exact case_n4
  · exact absurd rfl hne5

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385676.main := by
  intro h1 h2 n hn hne1 hne5
  by_cases h5 : n ≤ 5
  · exact small_cases n hn hne1 hne5 h5
  by_cases h100 : n ≤ 100
  · exact h1 n (by omega) h100
  · exact h2 n (by omega)

end OMA.R_oeis_a385676_R1
