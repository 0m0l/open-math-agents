import OMAReductions.R_oeis_a078719_R1

/-!
The odd-term count is invariant under doubling. Exact certificates for small
odd cores therefore apply to unbounded dyadic families.
Credit: @kimihiro64; builds on @bepolabs's merged reduction.
-/

namespace OMA.R_oeis_a078719_R1_H2_R1

open OMA.S_oeis_a078719 OMA.R_oeis_a078719_R1
open scoped BigOperators

private theorem aDouble (n : ℕ) : a (2 * n) = a n := by
  have h0 : (2 * n) % 2 = 0 := by omega
  have hs : collatz (2 * n) = n := by simp [collatz, h0]
  have shift (i : ℕ) : collatz^[i+1] (2 * n) = collatz^[i] n := by
    rw [Function.iterate_succ_apply, hs]
  by_cases h : ∃ j, collatz^[j] n = 1
  · let j := Nat.find h
    have hj : collatz^[j] n = 1 := Nat.find_spec h
    have hmin (i : ℕ) (hi : i < j) : collatz^[i] n ≠ 1 := Nat.find_min h hi
    have hk : collatz^[j+1] (2*n) = 1 := (shift j).trans hj
    have hkm (i : ℕ) (hi : i < j+1) : collatz^[i] (2*n) ≠ 1 := by
      cases i with
      | zero => simp only [Function.iterate_zero, id_eq]; omega
      | succ i => rw [shift]; exact hmin i (by omega)
    rw [a_of _ _ hk hkm, a_of _ _ hj hmin]
    congr 1
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
    simp [shift, h0]
  · have h' : ¬ ∃ j, collatz^[j] (2*n) = 1 := by
      rintro ⟨j,hj⟩
      cases j with
      | zero => simp only [Function.iterate_zero, id_eq] at hj; omega
      | succ j => exact h ⟨j,(shift j).symm.trans hj⟩
    unfold a
    rw [if_neg h', if_neg h]

private theorem aDyadic (k m : ℕ) : a (2 ^ k * m) = a m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, aDouble, ih]

private theorem oddCore (n : ℕ) (hn : 0 < n) :
    ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨q,hq⟩ := he
      have hqn : q < n := by omega
      have hq0 : 0 < q := by omega
      obtain ⟨k,m,hm,hqm⟩ := ih q hqn hq0
      refine ⟨k+1,m,hm,?_⟩
      rw [pow_succ',mul_assoc,← hqm]
      omega
    · exact ⟨0,n,ho,by simp⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private theorem smallOdd (m : ℕ) (hm : Odd m) (hu : m ≤ 63) :
    a m < (2 * m : ℕ) := by
  by_cases h1 : m = 1
  · subst m
    rw [a_of 1 0 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h3 : m = 3
  · subst m
    rw [a_of 3 7 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h5 : m = 5
  · subst m
    rw [a_of 5 5 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h7 : m = 7
  · subst m
    rw [a_of 7 16 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h9 : m = 9
  · subst m
    rw [a_of 9 19 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h11 : m = 11
  · subst m
    rw [a_of 11 14 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h13 : m = 13
  · subst m
    rw [a_of 13 9 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h15 : m = 15
  · subst m
    rw [a_of 15 17 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h17 : m = 17
  · subst m
    rw [a_of 17 12 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h19 : m = 19
  · subst m
    rw [a_of 19 20 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h21 : m = 21
  · subst m
    rw [a_of 21 7 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h23 : m = 23
  · subst m
    rw [a_of 23 15 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h25 : m = 25
  · subst m
    rw [a_of 25 23 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h27 : m = 27
  · subst m
    rw [a_of 27 111 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h29 : m = 29
  · subst m
    rw [a_of 29 18 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h31 : m = 31
  · subst m
    rw [a_of 31 106 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h33 : m = 33
  · subst m
    rw [a_of 33 26 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h35 : m = 35
  · subst m
    rw [a_of 35 13 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h37 : m = 37
  · subst m
    rw [a_of 37 21 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h39 : m = 39
  · subst m
    rw [a_of 39 34 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h41 : m = 41
  · subst m
    rw [a_of 41 109 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h43 : m = 43
  · subst m
    rw [a_of 43 29 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h45 : m = 45
  · subst m
    rw [a_of 45 16 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h47 : m = 47
  · subst m
    rw [a_of 47 104 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h49 : m = 49
  · subst m
    rw [a_of 49 24 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h51 : m = 51
  · subst m
    rw [a_of 51 24 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h53 : m = 53
  · subst m
    rw [a_of 53 11 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h55 : m = 55
  · subst m
    rw [a_of 55 112 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h57 : m = 57
  · subst m
    rw [a_of 57 32 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h59 : m = 59
  · subst m
    rw [a_of 59 32 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h61 : m = 61
  · subst m
    rw [a_of 61 19 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  by_cases h63 : m = 63
  · subst m
    rw [a_of 63 107 (by decide +kernel) (by decide +kernel)]
    decide +kernel
  rw [Nat.odd_iff] at hm
  interval_cases m <;> simp_all

/-- Residual odd cores above 63, after one doubling. -/
def H1 : Prop := ∀ m : ℕ, Odd m → 63 < m → a m ≠ (2 * m : ℕ)

/-- Residual odd cores above 63, after at least two doublings. -/
def H2 : Prop := ∀ m k : ℕ, Odd m → 63 < m → a m ≠ (2 ^ (k + 2) * m : ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a078719_R1.H2 := by
  intro h1 h2 n hn he
  obtain ⟨k,m,hm,rfl⟩ := oddCore n (by omega)
  have hk : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, pow_zero, one_mul] at he
    obtain ⟨u,hu⟩ := hm
    obtain ⟨v,hv⟩ := he
    omega
  rw [aDyadic]
  by_cases hl : m ≤ 63
  · have hm' := smallOdd m hm hl
    have hpow : 2 ≤ (2 : ℕ) ^ k := by
      change 2 ^ 1 ≤ (2 : ℕ) ^ k
      exact Nat.pow_le_pow_right (by decide) hk
    have hp := Nat.mul_le_mul_right m hpow
    exact ne_of_lt (hm'.trans_le (by exact_mod_cast hp))
  · cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simpa using h1 m hm (by omega)
      | succ k => exact h2 m k hm (by omega)

end OMA.R_oeis_a078719_R1_H2_R1

