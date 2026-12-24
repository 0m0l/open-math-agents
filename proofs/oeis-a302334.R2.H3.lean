import OMAReductions.R_oeis_a302334_R2

/-! A kernel-checkable finite certificate for the binomial smoothing of primes. Credit: @vubui. -/

namespace PrimeSmoothing
open OMA.S_oeis_a302334


private def table : Array ℕ := #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private lemma table_correct (k : ℕ) (hk : k < 97) : Nat.nth Nat.Prime k = table[k]! := by
  have cert (i : Fin 97) :
      Nat.Prime (table[i.val]!) ∧ Nat.count Nat.Prime (table[i.val]!) = i.val := by
    decide +revert
  obtain ⟨hp, hc⟩ := cert ⟨k,hk⟩
  calc
    _ = Nat.nth Nat.Prime (Nat.count Nat.Prime (table[k]!)) := congrArg (Nat.nth Nat.Prime) hc.symm
    _ = _ := Nat.nth_count hp

private def row (n : ℕ) : ℕ :=
  let m := 2*n-2
  (∑ k ∈ Finset.range (m+1), (Nat.descFactorial m k / k.factorial)*table[k]!) / 2^m

private lemma row_correct (n : ℕ) (hn : n ≤ 49) : a n = row n := by
  unfold a row
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.choose_eq_descFactorial_div_factorial, table_correct k (by simp at hk; omega)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem first_47 (n : ℕ) (hn : 1 ≤ n) (hn' : n < 48) :
    -2 ≤ (a (n+2) : ℤ) - 2*(a (n+1):ℤ) + a n ∧
    (a (n+2):ℤ) - 2*(a (n+1):ℤ) + a n ≤ 2 := by
  have cert (i : Fin 47) :
      -2 ≤ (row (i.val+3):ℤ)-2*(row (i.val+2):ℤ)+row (i.val+1) ∧
      (row (i.val+3):ℤ)-2*(row (i.val+2):ℤ)+row (i.val+1) ≤ 2 := by
    decide +revert
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [row_correct (i+1+2) (by omega), row_correct (i+1+1) (by omega), row_correct (i+1) (by omega)]
  exact cert ⟨i,by omega⟩

end PrimeSmoothing

theorem OMA.solution : OMA.R_oeis_a302334_R2.H3 := PrimeSmoothing.first_47
