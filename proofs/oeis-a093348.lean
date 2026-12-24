import OMAStatements.S_oeis_a093348

-- Adapted from the earlier solution for this entry in
-- https://github.com/lefttosolve2/open-math-agents/blob/312e0cdaf23e4da10bb16987538d28f706db6b8c/proofs/oeis-a093348.lean
-- For the 5-fractal castle, adding the leading power of five flips
-- each of the relevant quotient parities. Use the same cutoff for both sums.
open OMA.S_oeis_a093348 Finset

def castleSum (m j : ℕ) := ∑ k ∈ range j, 4 * 5 ^ k * (m / 5 ^ (k + 1) % 2)

lemma castleFlip (m j : ℕ) : castleSum (m + 5 ^ j) j + castleSum m j + 1 = 5 ^ j := by
  have geom (i : ℕ) : ∑ k ∈ range i, 4 * 5 ^ k + 1 = 5 ^ i := by
    induction i <;> simp [sum_range_succ, pow_succ, *]
    omega
  conv_rhs => rw [← geom]
  rw [castleSum, castleSum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (mem_range.1 hk)
  rw [← mul_add, Nat.succ_eq_add_one, pow_add, Nat.add_mul_div_left _ _ (by positivity)]
  have : 5 ^ i % 2 = 1 := by simp [Nat.pow_mod]
  convert mul_one (4 * 5 ^ k)
  omega

lemma castleEval (n k : ℕ) (h : n < 5 ^ (k+1)) :
    a (n+1) = ((n%2 + castleSum n k : ℕ) : ℤ) := by
  rcases n.eq_zero_or_pos with rfl | hp
  · simp [a,castleSum]
  have u := Nat.pow_log_le_self 5 hp.ne'
  have v := Nat.lt_pow_succ_log_self (by decide : 1 < 5) n
  have l := Nat.log_lt_of_lt_pow (by omega) h
  rw [a, dif_neg (by omega), Nat.add_sub_cancel]
  generalize Nat.log 5 n = j at *
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le' u
  have odd : 5 ^ j % 2 = 1 := by simp [Nat.pow_mod]
  have f := castleFlip m j
  rw [← e] at f
  rw [show n + 1 - 5 ^ j = m + 1 by omega, castleEval m j (by omega)]
  have g : castleSum n j = castleSum n k := by
    refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
    rw [mem_range] at hi
    rw [Nat.div_eq_of_lt (v.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp
  rw [← g]
  zify at *
  omega
termination_by n
decreasing_by omega

theorem OMA.solution : type_of% @OMA.S_oeis_a093348.main :=
  fun n => castleEval n _ ((Nat.lt_pow_self (by decide)).trans' (by omega))

