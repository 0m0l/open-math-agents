import OMAStatements.S_oeis_a185087

/-!
OEIS A185087 (Paul Barry), recurrence by R. J. Mathar. https://oeis.org/A185087
Left to Solve statement #9547 and first proof #10795, shortened in #18817 and #173304.
https://github.com/lefttosolve2/open-math-agents/pull/10795
Modified by @science-prince under Apache-2.0. The telescoping certificate below
uses three adjacent rows of binomial coefficients and works over ℤ throughout.
-/

open Finset OMA.S_oeis_a185087

private def B (n k : ℕ) : ℤ := (n - k).choose k

private lemma outside {n k : ℕ} (h : n < 2 * k) : B n k = 0 := by
  rw [B, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma row (n k : ℕ) :
    ((n : ℤ) + 1 - 2 * k) * B (n + 1) k = ((n : ℤ) + 1 - k) * B n k := by
  by_cases h : n + 1 < 2 * k
  · rw [outside h, outside (show n < 2 * k by omega), mul_zero, mul_zero]
  have u : k ≤ n := by omega
  have v : k ≤ n - k + 1 := by omega
  have e := congrArg (Nat.cast (R := ℤ)) (Nat.choose_mul_succ_eq (n - k) k)
  push_cast [u, v] at e
  unfold B
  rw [show n + 1 - k = n - k + 1 by omega]
  linear_combination -e

private lemma pascal (n k : ℕ) :
    B (n + 2) (k + 1) = B n k + B (n + 1) (k + 1) := by
  by_cases h : k ≤ n
  · unfold B
    rw [show n + 2 - (k + 1) = n - k + 1 by omega, Nat.add_sub_add_right,
      Nat.choose_succ_succ', Nat.cast_add]
  · rw [outside (show n + 2 < 2 * (k + 1) by omega), outside (show n < 2 * k by omega),
      outside (show n + 1 < 2 * (k + 1) by omega), add_zero]

private lemma cat (k : ℕ) :
    ((k : ℤ) + 2) * catalan (k + 1) = (4 * (k : ℤ) + 2) * catalan k := by
  have e : (k + 2) * catalan (k + 1) = (4 * k + 2) * catalan k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
    rw [succ_mul_catalan_eq_centralBinom (k + 1), Nat.succ_mul_centralBinom_succ,
      ← succ_mul_catalan_eq_centralBinom, Nat.succ_eq_add_one k]
    ring
  exact_mod_cast e

private def term (n k : ℕ) := B n k * catalan (k + 1)

-- The recurrence is evaluated at n + 3. Pascal turns the shifted bracket
-- into 2 * B (n + 1) k - B n k, leaving just three row identities.
private def G (n k : ℕ) :=
  -(((k : ℤ) + 2) * catalan (k + 1)) *
    (2 * B (n + 3) k - 3 * B (n + 2) k + B (n + 1) k)

private lemma step (n k : ℕ) :
    ((n : ℤ) + 3 + 4) * term (n + 3) k -
      (2 * ((n : ℤ) + 3) + 5) * term (n + 2) k -
      3 * ((n : ℤ) + 3 + 1) * term (n + 1) k +
      2 * (2 * ((n : ℤ) + 3) - 1) * term n k = G n (k + 1) - G n k := by
  unfold term G
  rw [cat (k + 1), pascal (n + 1) k, pascal n k]
  have r := row (n + 1) k
  have s := row (n + 2) k
  push_cast at r s ⊢
  linear_combination (catalan (k + 1) : ℤ) * (s - r - 4 * row n k)

private lemma pad {n m : ℕ} (h : n < m) : (a n : ℤ) = ∑ k ∈ range m, term n k := by
  unfold a
  push_cast
  change ∑ k ∈ range (n / 2 + 1), term n k = _
  refine sum_subset (range_mono (show n / 2 + 1 ≤ m by omega)) ?_
  intro k _ hk
  rw [mem_range] at hk
  rw [term, outside (show n < 2 * k by omega), zero_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a185087.main := by
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 3 = n by omega, pad (show n + 3 < n + 4 by omega), pad (show n + 2 < n + 4 by omega),
    pad (show n + 1 < n + 4 by omega), pad (show n < n + 4 by omega)]
  push_cast
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  rw [sum_congr rfl fun k _ => step n k, sum_range_sub]
  have z : G n 0 = 0 := by norm_num [G, B]
  rw [z, G, outside (show n + 3 < 2 * (n + 4) by omega),
    outside (show n + 2 < 2 * (n + 4) by omega), outside (show n + 1 < 2 * (n + 4) by omega)]
  ring
