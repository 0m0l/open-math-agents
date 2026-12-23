import OMAReductions.R_mo_207565_R2

-- Reduction credited to @bigdegenenergy.

open OMA.S_mo_207565 (d)

private def primeTable (n : ℕ) : ℕ :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
    127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
    193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
    269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
    349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
    431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
    503, 509, 521, 523, 541, 547, 557, 563, 569] : List ℕ).getD n 0

-- Check primality and the number of smaller primes, so omissions are ruled out.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem primeTable_cert : ∀ i : Fin 104,
    Nat.Prime (primeTable i.val) ∧ Nat.count Nat.Prime (primeTable i.val) = i.val := by
  decide +kernel

private theorem nth_prime_eq_table (n : ℕ) (hn : n < 104) :
    Nat.nth Nat.Prime n = primeTable n := by
  obtain ⟨hp, hc⟩ := primeTable_cert ⟨n, hn⟩
  change Nat.Prime (primeTable n) at hp
  change Nat.count Nat.Prime (primeTable n) = n at hc
  simpa only [hc] using Nat.nth_count hp

private def sumTerms (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => sumTerms f m + f m

private theorem sumTerms_eq_sum (f : ℕ → ℤ) (m : ℕ) :
    sumTerms f m = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [sumTerms]
  | succ m ih => rw [sumTerms, ih, Finset.sum_range_succ]

private def diffTable (k : ℕ) : ℤ :=
  sumTerms (fun i => (-1) ^ i * (Nat.fast_choose k i : ℤ) * (primeTable (k - i) : ℤ)) (k + 1)

private theorem diffTable_eq_d (k : ℕ) (hk : k < 104) : diffTable k = d k := by
  unfold diffTable d
  rw [sumTerms_eq_sum, ← Nat.choose_eq_fast_choose]
  apply Finset.sum_congr rfl
  intro i hi
  rw [nth_prime_eq_table (k - i) (by omega)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem diffTable_cert : ∀ k : Fin 101, 0 < diffTable k.val →
    0 < diffTable (k.val + 1) ∨ 0 < diffTable (k.val + 2) ∨ 0 < diffTable (k.val + 3) := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_207565_R2.H1 := by
  intro k hk hle hp
  have h := diffTable_cert ⟨k, by omega⟩
  change 0 < diffTable k →
    0 < diffTable (k + 1) ∨ 0 < diffTable (k + 2) ∨ 0 < diffTable (k + 3) at h
  rw [diffTable_eq_d k (by omega), diffTable_eq_d (k + 1) (by omega),
    diffTable_eq_d (k + 2) (by omega), diffTable_eq_d (k + 3) (by omega)] at h
  exact h hp
