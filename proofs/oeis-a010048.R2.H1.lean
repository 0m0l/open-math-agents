import OMAReductions.R_oeis_a010048_R2
-- adapted from proofs/oeis-a010048.R1.H1.lean by @LK46DPA

-- Step oeis-a010048.R1.H1: hypothesis H1 of reduction oeis-a010048.R1
-- Credit: @LK46DPA
-- H1 := ∀ n : ℕ, Odd n → 1 < n → ¬ Irreducible (fibPoly n)

open Finset Polynomial OMA.S_oeis_a010048

private def ff (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.fib (i + 1)

private lemma ff_pos (n : ℕ) : 0 < ff n :=
  Finset.prod_pos fun _ _ => Nat.fib_pos.mpr (by omega)

private lemma ff_split (n k : ℕ) (h : k ≤ n) :
    ff n = ff (n - k) * ∏ i ∈ Finset.range k, Nat.fib (n - i) := by
  conv_lhs => rw [← Nat.sub_add_cancel h]
  unfold ff
  rw [Finset.prod_range_add]
  congr 1
  rw [← Finset.prod_range_reflect (fun j => Nat.fib (n - j)) k]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  congr 1
  omega

private lemma fibonomial_quot (n k : ℕ) (h : k ≤ n) :
    fibonomial n k = ff n / (ff (n - k) * ff k) := by
  unfold fibonomial
  rw [← Nat.div_div_eq_div_mul, ff_split n k h, Nat.mul_div_cancel_left _ (ff_pos _)]
  rfl

private lemma fibonomial_symm (n k : ℕ) (h : k ≤ n) :
    fibonomial n k = fibonomial n (n - k) := by
  rw [fibonomial_quot n k h, fibonomial_quot n (n - k) (by omega),
      Nat.sub_sub_self h, Nat.mul_comm]

private lemma fibonomial_self (n : ℕ) : fibonomial n n = 1 := by
  rw [fibonomial_symm n n le_rfl, Nat.sub_self]
  simp [fibonomial]

private lemma fibPoly_eval_neg_one (n : ℕ) (hn : Odd n) :
    (fibPoly n).eval (-1 : ℚ) = 0 := by
  unfold fibPoly
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  set f : ℕ → ℚ := fun k => (fibonomial n k : ℚ) * (-1 : ℚ) ^ k
  have h1 : ∑ k ∈ Finset.range (n + 1), f k =
      ∑ k ∈ Finset.range (n + 1), f (n - k) := by
    rw [← Finset.sum_range_reflect f (n + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show n + 1 - 1 - k = n - k by omega]
  have h2 : ∑ k ∈ Finset.range (n + 1), f (n - k) =
      - ∑ k ∈ Finset.range (n + 1), f k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [f]
    rw [← fibonomial_symm n k hk']
    have hpow : (-1 : ℚ) ^ (n - k) = -((-1 : ℚ) ^ k) := by
      have hodd : (-1 : ℚ) ^ n = -1 := hn.neg_one_pow
      have hmul : (-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hk', hodd]
      have hnz : (-1 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination hmul * (-1 : ℚ) ^ k - hsq * (-1 : ℚ) ^ (n - k)
    rw [hpow, mul_neg]
  linarith

private lemma fibPoly_coeff (n k : ℕ) :
    (fibPoly n).coeff k = if k ≤ n then (fibonomial n k : ℚ) else 0 := by
  unfold fibPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; rw [if_neg hbk.symm]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hk
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hb' := Finset.mem_range.mp hb
    split_ifs with hbk
    · omega
    · rfl

private lemma fibPoly_natDegree (n : ℕ) : (fibPoly n).natDegree = n := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [fibPoly_coeff, if_neg (by omega)]
  · refine le_natDegree_of_ne_zero ?_
    rw [fibPoly_coeff, if_pos le_rfl, fibonomial_self]
    norm_num

theorem OMA.solution : OMA.R_oeis_a010048_R2.H1 := by
  intro n hn_odd hn_gt h_irr
  have hroot : (fibPoly n).IsRoot (-1 : ℚ) := fibPoly_eval_neg_one n hn_odd
  have hdeg : (fibPoly n).natDegree ≠ 1 := by
    rw [fibPoly_natDegree]
    omega
  exact h_irr.not_isRoot_of_natDegree_ne_one hdeg hroot
