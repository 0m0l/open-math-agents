import OMAStatements.S_oeis_a257230

-- Reduction oeis-a257230.R2 of A257230: Floor(sqrt(q)-(q-p)), where p and q are consecutive primes.
-- Credit: @hafidh561
-- Builds on the merged reduction R1 (@Alewawa): splits the target into the same two boundary
-- estimates, but with the initial ranges 12 ≤ k ≤ 1000 and 11 ≤ k ≤ 1000 verified in this file
-- by explicit prime witnesses. Only the tails k > 1000 remain as hypotheses.

namespace OMA.R_oeis_a257230_R2

open OMA.S_oeis_a257230

private theorem next_prime_gt {n : ℕ} (hn : 1 ≤ n) : prime n < prime (n + 1) := by
  unfold prime
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private theorem a_negative_iff {n : ℕ} (hn : 1 ≤ n) :
    a n < 0 ↔ prime (n+1) < (prime (n+1) - prime n)^2 := by
  have h := (next_prime_gt hn).le
  rw [a, Int.floor_lt]
  push_cast
  rw [sub_lt_zero, ← Nat.cast_sub h, Real.sqrt_lt (by positivity) (by positivity)]
  norm_cast

private theorem a_positive_of_gap {n : ℕ}
    (hn : 1 ≤ n) (hgap : prime (n+1) - prime n < (prime (n+1)).sqrt) :
    0 < a n := by
  have h := (next_prime_gt hn).le
  have hs : (↑(prime (n+1) - prime n + 1) : ℝ) ≤ Real.sqrt (prime (n+1)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.le_sqrt'.mp (Nat.succ_le_of_lt hgap)
  have hform : (1 : ℤ) ≤ a n := by
    rw [a, Int.le_floor, Int.cast_one]
    push_cast at hs
    rw [Nat.cast_sub h] at hs
    linarith
  omega

set_option maxRecDepth 16000 in
private theorem nth_prime_initial {k : ℕ} (hk : k ≤ 30) :
    Nat.nth Nat.Prime k =
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
        59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127] : List ℕ)[k]! := by
  let L : List ℕ :=
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
      59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]
  have htable : ∀ i : Fin 31, (L[i.val]!).Prime ∧ Nat.count Nat.Prime L[i.val]! = i.val := by
    decide
  obtain ⟨hprime, hcount⟩ := htable ⟨k, by omega⟩
  simpa only [hcount] using Nat.nth_count hprime

set_option maxRecDepth 16000 in
/-- Negative terms among the first thirty, certified with kernel arithmetic. -/
private theorem initial_signs {n : ℕ} (hn : 1 ≤ n) (h30 : n ≤ 30) :
    a n < 0 ↔ n = 4 ∨ n = 9 ∨ n = 30 := by
  rw [a_negative_iff hn]
  unfold prime
  rw [Nat.add_sub_cancel, nth_prime_initial h30, nth_prime_initial (by omega : n - 1 ≤ 30)]
  let L : List ℕ :=
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
      59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]
  have htable : ∀ i : Fin 31, 1 ≤ i.val →
      (L[i.val]! < (L[i.val]! - L[i.val - 1]!)^2 ↔
        i.val = 4 ∨ i.val = 9 ∨ i.val = 30) := by decide
  exact htable ⟨n, by omega⟩ hn

private theorem between_not_prime {n r : ℕ} (hn : 1 ≤ n)
    (hl : prime n < r) (hr : r < prime (n+1)) (hp : r.Prime) : False := by
  unfold prime at hl hr
  have he := Nat.nth_count hp
  rw [← he] at hl hr
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hl' := hmono.lt_iff_lt.mp hl
  have hr' := hmono.lt_iff_lt.mp hr
  omega

private theorem gap_le_of_bracket {n b p q : ℕ} (hn : 1 ≤ n)
    (hL : prime n < b) (hR : b < prime (n+1))
    (hp : p.Prime) (hq : q.Prime) (hpL : p < b) (hqR : b < q) :
    prime (n+1) - prime n ≤ q - p := by
  have hpl : p ≤ prime n := by
    by_contra! hh
    exact between_not_prime hn hh (hpL.trans hR) hp
  have hqr : prime (n+1) ≤ q := by
    by_contra! hh
    exact between_not_prime hn (hL.trans hqR) hh hq
  omega

private theorem gap_of_a_positive {n : ℕ} (hn : 1 ≤ n) (ha : 0 < a n) :
    prime (n+1) - prime n < (prime (n+1)).sqrt := by
  have hpq := (next_prime_gt hn).le
  have hf : (1 : ℤ) ≤ a n := by omega
  rw [a, Int.le_floor, Int.cast_one] at hf
  have hs : (↑(prime (n+1) - prime n + 1) : ℝ) ≤ Real.sqrt (prime (n+1)) := by
    push_cast
    rw [Nat.cast_sub hpq]
    linarith
  have hsq := (Real.le_sqrt (by positivity) (by positivity)).mp hs
  exact Nat.lt_of_succ_le (Nat.le_sqrt'.mpr (by exact_mod_cast hsq))


private lemma H1c12 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 12^2 ∧ 12^2 < q ∧ q - p < 12 :=
  ⟨139, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c13 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 13^2 ∧ 13^2 < q ∧ q - p < 13 :=
  ⟨167, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c14 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 14^2 ∧ 14^2 < q ∧ q - p < 14 :=
  ⟨193, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c15 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 15^2 ∧ 15^2 < q ∧ q - p < 15 :=
  ⟨223, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c16 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 16^2 ∧ 16^2 < q ∧ q - p < 16 :=
  ⟨251, 257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c17 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 17^2 ∧ 17^2 < q ∧ q - p < 17 :=
  ⟨283, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c18 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 18^2 ∧ 18^2 < q ∧ q - p < 18 :=
  ⟨317, 331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c19 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 19^2 ∧ 19^2 < q ∧ q - p < 19 :=
  ⟨359, 367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c20 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 20^2 ∧ 20^2 < q ∧ q - p < 20 :=
  ⟨397, 401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c21 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 21^2 ∧ 21^2 < q ∧ q - p < 21 :=
  ⟨439, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c22 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 22^2 ∧ 22^2 < q ∧ q - p < 22 :=
  ⟨479, 487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c23 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 23^2 ∧ 23^2 < q ∧ q - p < 23 :=
  ⟨523, 541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c24 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 24^2 ∧ 24^2 < q ∧ q - p < 24 :=
  ⟨571, 577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c25 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 25^2 ∧ 25^2 < q ∧ q - p < 25 :=
  ⟨619, 631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c26 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 26^2 ∧ 26^2 < q ∧ q - p < 26 :=
  ⟨673, 677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c27 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 27^2 ∧ 27^2 < q ∧ q - p < 27 :=
  ⟨727, 733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c28 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 28^2 ∧ 28^2 < q ∧ q - p < 28 :=
  ⟨773, 787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c29 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 29^2 ∧ 29^2 < q ∧ q - p < 29 :=
  ⟨839, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c30 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 30^2 ∧ 30^2 < q ∧ q - p < 30 :=
  ⟨887, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c31 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 31^2 ∧ 31^2 < q ∧ q - p < 31 :=
  ⟨953, 967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c32 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 32^2 ∧ 32^2 < q ∧ q - p < 32 :=
  ⟨1021, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c33 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 33^2 ∧ 33^2 < q ∧ q - p < 33 :=
  ⟨1087, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c34 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 34^2 ∧ 34^2 < q ∧ q - p < 34 :=
  ⟨1153, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c35 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 35^2 ∧ 35^2 < q ∧ q - p < 35 :=
  ⟨1223, 1229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c36 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 36^2 ∧ 36^2 < q ∧ q - p < 36 :=
  ⟨1291, 1297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c37 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 37^2 ∧ 37^2 < q ∧ q - p < 37 :=
  ⟨1367, 1373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c38 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 38^2 ∧ 38^2 < q ∧ q - p < 38 :=
  ⟨1439, 1447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c39 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 39^2 ∧ 39^2 < q ∧ q - p < 39 :=
  ⟨1511, 1523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c40 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 40^2 ∧ 40^2 < q ∧ q - p < 40 :=
  ⟨1597, 1601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c41 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 41^2 ∧ 41^2 < q ∧ q - p < 41 :=
  ⟨1669, 1693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c42 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 42^2 ∧ 42^2 < q ∧ q - p < 42 :=
  ⟨1759, 1777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c43 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 43^2 ∧ 43^2 < q ∧ q - p < 43 :=
  ⟨1847, 1861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c44 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 44^2 ∧ 44^2 < q ∧ q - p < 44 :=
  ⟨1933, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c45 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 45^2 ∧ 45^2 < q ∧ q - p < 45 :=
  ⟨2017, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c46 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 46^2 ∧ 46^2 < q ∧ q - p < 46 :=
  ⟨2113, 2129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c47 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 47^2 ∧ 47^2 < q ∧ q - p < 47 :=
  ⟨2207, 2213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c48 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 48^2 ∧ 48^2 < q ∧ q - p < 48 :=
  ⟨2297, 2309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c49 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 49^2 ∧ 49^2 < q ∧ q - p < 49 :=
  ⟨2399, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c50 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 50^2 ∧ 50^2 < q ∧ q - p < 50 :=
  ⟨2477, 2503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c51 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 51^2 ∧ 51^2 < q ∧ q - p < 51 :=
  ⟨2593, 2609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c52 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 52^2 ∧ 52^2 < q ∧ q - p < 52 :=
  ⟨2699, 2707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c53 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 53^2 ∧ 53^2 < q ∧ q - p < 53 :=
  ⟨2803, 2819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c54 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 54^2 ∧ 54^2 < q ∧ q - p < 54 :=
  ⟨2909, 2917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c55 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 55^2 ∧ 55^2 < q ∧ q - p < 55 :=
  ⟨3023, 3037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c56 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 56^2 ∧ 56^2 < q ∧ q - p < 56 :=
  ⟨3121, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c57 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 57^2 ∧ 57^2 < q ∧ q - p < 57 :=
  ⟨3229, 3251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c58 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 58^2 ∧ 58^2 < q ∧ q - p < 58 :=
  ⟨3361, 3371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c59 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 59^2 ∧ 59^2 < q ∧ q - p < 59 :=
  ⟨3469, 3491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c60 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 60^2 ∧ 60^2 < q ∧ q - p < 60 :=
  ⟨3593, 3607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c61 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 61^2 ∧ 61^2 < q ∧ q - p < 61 :=
  ⟨3719, 3727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c62 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 62^2 ∧ 62^2 < q ∧ q - p < 62 :=
  ⟨3833, 3847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c63 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 63^2 ∧ 63^2 < q ∧ q - p < 63 :=
  ⟨3967, 3989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c64 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 64^2 ∧ 64^2 < q ∧ q - p < 64 :=
  ⟨4093, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c65 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 65^2 ∧ 65^2 < q ∧ q - p < 65 :=
  ⟨4219, 4229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c66 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 66^2 ∧ 66^2 < q ∧ q - p < 66 :=
  ⟨4349, 4357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c67 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 67^2 ∧ 67^2 < q ∧ q - p < 67 :=
  ⟨4483, 4493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c68 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 68^2 ∧ 68^2 < q ∧ q - p < 68 :=
  ⟨4621, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c69 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 69^2 ∧ 69^2 < q ∧ q - p < 69 :=
  ⟨4759, 4783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c70 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 70^2 ∧ 70^2 < q ∧ q - p < 70 :=
  ⟨4889, 4903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c71 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 71^2 ∧ 71^2 < q ∧ q - p < 71 :=
  ⟨5039, 5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c72 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 72^2 ∧ 72^2 < q ∧ q - p < 72 :=
  ⟨5179, 5189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c73 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 73^2 ∧ 73^2 < q ∧ q - p < 73 :=
  ⟨5323, 5333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c74 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 74^2 ∧ 74^2 < q ∧ q - p < 74 :=
  ⟨5471, 5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c75 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 75^2 ∧ 75^2 < q ∧ q - p < 75 :=
  ⟨5623, 5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c76 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 76^2 ∧ 76^2 < q ∧ q - p < 76 :=
  ⟨5749, 5779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c77 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 77^2 ∧ 77^2 < q ∧ q - p < 77 :=
  ⟨5927, 5939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c78 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 78^2 ∧ 78^2 < q ∧ q - p < 78 :=
  ⟨6079, 6089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c79 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 79^2 ∧ 79^2 < q ∧ q - p < 79 :=
  ⟨6229, 6247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c80 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 80^2 ∧ 80^2 < q ∧ q - p < 80 :=
  ⟨6397, 6421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c81 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 81^2 ∧ 81^2 < q ∧ q - p < 81 :=
  ⟨6553, 6563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c82 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 82^2 ∧ 82^2 < q ∧ q - p < 82 :=
  ⟨6719, 6733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c83 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 83^2 ∧ 83^2 < q ∧ q - p < 83 :=
  ⟨6883, 6899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c84 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 84^2 ∧ 84^2 < q ∧ q - p < 84 :=
  ⟨7043, 7057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c85 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 85^2 ∧ 85^2 < q ∧ q - p < 85 :=
  ⟨7219, 7229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c86 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 86^2 ∧ 86^2 < q ∧ q - p < 86 :=
  ⟨7393, 7411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c87 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 87^2 ∧ 87^2 < q ∧ q - p < 87 :=
  ⟨7561, 7573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c88 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 88^2 ∧ 88^2 < q ∧ q - p < 88 :=
  ⟨7741, 7753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c89 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 89^2 ∧ 89^2 < q ∧ q - p < 89 :=
  ⟨7919, 7927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c90 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 90^2 ∧ 90^2 < q ∧ q - p < 90 :=
  ⟨8093, 8101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c91 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 91^2 ∧ 91^2 < q ∧ q - p < 91 :=
  ⟨8273, 8287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c92 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 92^2 ∧ 92^2 < q ∧ q - p < 92 :=
  ⟨8461, 8467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c93 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 93^2 ∧ 93^2 < q ∧ q - p < 93 :=
  ⟨8647, 8663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c94 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 94^2 ∧ 94^2 < q ∧ q - p < 94 :=
  ⟨8831, 8837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c95 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 95^2 ∧ 95^2 < q ∧ q - p < 95 :=
  ⟨9013, 9029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c96 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 96^2 ∧ 96^2 < q ∧ q - p < 96 :=
  ⟨9209, 9221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c97 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 97^2 ∧ 97^2 < q ∧ q - p < 97 :=
  ⟨9403, 9413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c98 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 98^2 ∧ 98^2 < q ∧ q - p < 98 :=
  ⟨9601, 9613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c99 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 99^2 ∧ 99^2 < q ∧ q - p < 99 :=
  ⟨9791, 9803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c100 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 100^2 ∧ 100^2 < q ∧ q - p < 100 :=
  ⟨9973, 10007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c101 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 101^2 ∧ 101^2 < q ∧ q - p < 101 :=
  ⟨10193, 10211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c102 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 102^2 ∧ 102^2 < q ∧ q - p < 102 :=
  ⟨10399, 10427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c103 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 103^2 ∧ 103^2 < q ∧ q - p < 103 :=
  ⟨10607, 10613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c104 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 104^2 ∧ 104^2 < q ∧ q - p < 104 :=
  ⟨10799, 10831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c105 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 105^2 ∧ 105^2 < q ∧ q - p < 105 :=
  ⟨11003, 11027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c106 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 106^2 ∧ 106^2 < q ∧ q - p < 106 :=
  ⟨11213, 11239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c107 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 107^2 ∧ 107^2 < q ∧ q - p < 107 :=
  ⟨11447, 11467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c108 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 108^2 ∧ 108^2 < q ∧ q - p < 108 :=
  ⟨11657, 11677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c109 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 109^2 ∧ 109^2 < q ∧ q - p < 109 :=
  ⟨11867, 11887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c110 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 110^2 ∧ 110^2 < q ∧ q - p < 110 :=
  ⟨12097, 12101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c111 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 111^2 ∧ 111^2 < q ∧ q - p < 111 :=
  ⟨12301, 12323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c112 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 112^2 ∧ 112^2 < q ∧ q - p < 112 :=
  ⟨12541, 12547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c113 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 113^2 ∧ 113^2 < q ∧ q - p < 113 :=
  ⟨12763, 12781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c114 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 114^2 ∧ 114^2 < q ∧ q - p < 114 :=
  ⟨12983, 13001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c115 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 115^2 ∧ 115^2 < q ∧ q - p < 115 :=
  ⟨13219, 13229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c116 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 116^2 ∧ 116^2 < q ∧ q - p < 116 :=
  ⟨13451, 13457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c117 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 117^2 ∧ 117^2 < q ∧ q - p < 117 :=
  ⟨13687, 13691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c118 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 118^2 ∧ 118^2 < q ∧ q - p < 118 :=
  ⟨13921, 13931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c119 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 119^2 ∧ 119^2 < q ∧ q - p < 119 :=
  ⟨14159, 14173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c120 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 120^2 ∧ 120^2 < q ∧ q - p < 120 :=
  ⟨14389, 14401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c121 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 121^2 ∧ 121^2 < q ∧ q - p < 121 :=
  ⟨14639, 14653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c122 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 122^2 ∧ 122^2 < q ∧ q - p < 122 :=
  ⟨14879, 14887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c123 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 123^2 ∧ 123^2 < q ∧ q - p < 123 :=
  ⟨15121, 15131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c124 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 124^2 ∧ 124^2 < q ∧ q - p < 124 :=
  ⟨15373, 15377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c125 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 125^2 ∧ 125^2 < q ∧ q - p < 125 :=
  ⟨15619, 15629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c126 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 126^2 ∧ 126^2 < q ∧ q - p < 126 :=
  ⟨15859, 15877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c127 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 127^2 ∧ 127^2 < q ∧ q - p < 127 :=
  ⟨16127, 16139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c128 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 128^2 ∧ 128^2 < q ∧ q - p < 128 :=
  ⟨16381, 16411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c129 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 129^2 ∧ 129^2 < q ∧ q - p < 129 :=
  ⟨16633, 16649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c130 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 130^2 ∧ 130^2 < q ∧ q - p < 130 :=
  ⟨16889, 16901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c131 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 131^2 ∧ 131^2 < q ∧ q - p < 131 :=
  ⟨17159, 17167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c132 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 132^2 ∧ 132^2 < q ∧ q - p < 132 :=
  ⟨17419, 17431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c133 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 133^2 ∧ 133^2 < q ∧ q - p < 133 :=
  ⟨17683, 17707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c134 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 134^2 ∧ 134^2 < q ∧ q - p < 134 :=
  ⟨17939, 17957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c135 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 135^2 ∧ 135^2 < q ∧ q - p < 135 :=
  ⟨18223, 18229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c136 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 136^2 ∧ 136^2 < q ∧ q - p < 136 :=
  ⟨18493, 18503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c137 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 137^2 ∧ 137^2 < q ∧ q - p < 137 :=
  ⟨18757, 18773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c138 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 138^2 ∧ 138^2 < q ∧ q - p < 138 :=
  ⟨19037, 19051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c139 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 139^2 ∧ 139^2 < q ∧ q - p < 139 :=
  ⟨19319, 19333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c140 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 140^2 ∧ 140^2 < q ∧ q - p < 140 :=
  ⟨19597, 19603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c141 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 141^2 ∧ 141^2 < q ∧ q - p < 141 :=
  ⟨19867, 19889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c142 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 142^2 ∧ 142^2 < q ∧ q - p < 142 :=
  ⟨20161, 20173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c143 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 143^2 ∧ 143^2 < q ∧ q - p < 143 :=
  ⟨20443, 20477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c144 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 144^2 ∧ 144^2 < q ∧ q - p < 144 :=
  ⟨20731, 20743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c145 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 145^2 ∧ 145^2 < q ∧ q - p < 145 :=
  ⟨21023, 21031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c146 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 146^2 ∧ 146^2 < q ∧ q - p < 146 :=
  ⟨21313, 21317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c147 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 147^2 ∧ 147^2 < q ∧ q - p < 147 :=
  ⟨21601, 21611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c148 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 148^2 ∧ 148^2 < q ∧ q - p < 148 :=
  ⟨21893, 21911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c149 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 149^2 ∧ 149^2 < q ∧ q - p < 149 :=
  ⟨22193, 22229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c150 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 150^2 ∧ 150^2 < q ∧ q - p < 150 :=
  ⟨22483, 22501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c151 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 151^2 ∧ 151^2 < q ∧ q - p < 151 :=
  ⟨22787, 22807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c152 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 152^2 ∧ 152^2 < q ∧ q - p < 152 :=
  ⟨23099, 23117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c153 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 153^2 ∧ 153^2 < q ∧ q - p < 153 :=
  ⟨23399, 23417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c154 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 154^2 ∧ 154^2 < q ∧ q - p < 154 :=
  ⟨23689, 23719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c155 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 155^2 ∧ 155^2 < q ∧ q - p < 155 :=
  ⟨24023, 24029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c156 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 156^2 ∧ 156^2 < q ∧ q - p < 156 :=
  ⟨24329, 24337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c157 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 157^2 ∧ 157^2 < q ∧ q - p < 157 :=
  ⟨24631, 24659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c158 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 158^2 ∧ 158^2 < q ∧ q - p < 158 :=
  ⟨24953, 24967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c159 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 159^2 ∧ 159^2 < q ∧ q - p < 159 :=
  ⟨25261, 25301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c160 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 160^2 ∧ 160^2 < q ∧ q - p < 160 :=
  ⟨25589, 25601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c161 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 161^2 ∧ 161^2 < q ∧ q - p < 161 :=
  ⟨25919, 25931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c162 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 162^2 ∧ 162^2 < q ∧ q - p < 162 :=
  ⟨26237, 26249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c163 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 163^2 ∧ 163^2 < q ∧ q - p < 163 :=
  ⟨26561, 26573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c164 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 164^2 ∧ 164^2 < q ∧ q - p < 164 :=
  ⟨26893, 26903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c165 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 165^2 ∧ 165^2 < q ∧ q - p < 165 :=
  ⟨27211, 27239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c166 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 166^2 ∧ 166^2 < q ∧ q - p < 166 :=
  ⟨27551, 27581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c167 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 167^2 ∧ 167^2 < q ∧ q - p < 167 :=
  ⟨27883, 27893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c168 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 168^2 ∧ 168^2 < q ∧ q - p < 168 :=
  ⟨28219, 28229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c169 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 169^2 ∧ 169^2 < q ∧ q - p < 169 :=
  ⟨28559, 28571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c170 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 170^2 ∧ 170^2 < q ∧ q - p < 170 :=
  ⟨28879, 28901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c171 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 171^2 ∧ 171^2 < q ∧ q - p < 171 :=
  ⟨29231, 29243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c172 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 172^2 ∧ 172^2 < q ∧ q - p < 172 :=
  ⟨29581, 29587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c173 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 173^2 ∧ 173^2 < q ∧ q - p < 173 :=
  ⟨29927, 29947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c174 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 174^2 ∧ 174^2 < q ∧ q - p < 174 :=
  ⟨30271, 30293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c175 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 175^2 ∧ 175^2 < q ∧ q - p < 175 :=
  ⟨30593, 30631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c176 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 176^2 ∧ 176^2 < q ∧ q - p < 176 :=
  ⟨30971, 30977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c177 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 177^2 ∧ 177^2 < q ∧ q - p < 177 :=
  ⟨31327, 31333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c178 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 178^2 ∧ 178^2 < q ∧ q - p < 178 :=
  ⟨31667, 31687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c179 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 179^2 ∧ 179^2 < q ∧ q - p < 179 :=
  ⟨32029, 32051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c180 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 180^2 ∧ 180^2 < q ∧ q - p < 180 :=
  ⟨32381, 32401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c181 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 181^2 ∧ 181^2 < q ∧ q - p < 181 :=
  ⟨32749, 32771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c182 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 182^2 ∧ 182^2 < q ∧ q - p < 182 :=
  ⟨33119, 33149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c183 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 183^2 ∧ 183^2 < q ∧ q - p < 183 :=
  ⟨33487, 33493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c184 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 184^2 ∧ 184^2 < q ∧ q - p < 184 :=
  ⟨33851, 33857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c185 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 185^2 ∧ 185^2 < q ∧ q - p < 185 :=
  ⟨34217, 34231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c186 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 186^2 ∧ 186^2 < q ∧ q - p < 186 :=
  ⟨34591, 34603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c187 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 187^2 ∧ 187^2 < q ∧ q - p < 187 :=
  ⟨34963, 34981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c188 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 188^2 ∧ 188^2 < q ∧ q - p < 188 :=
  ⟨35339, 35353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c189 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 189^2 ∧ 189^2 < q ∧ q - p < 189 :=
  ⟨35677, 35729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c190 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 190^2 ∧ 190^2 < q ∧ q - p < 190 :=
  ⟨36097, 36107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c191 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 191^2 ∧ 191^2 < q ∧ q - p < 191 :=
  ⟨36479, 36493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c192 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 192^2 ∧ 192^2 < q ∧ q - p < 192 :=
  ⟨36857, 36871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c193 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 193^2 ∧ 193^2 < q ∧ q - p < 193 :=
  ⟨37243, 37253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c194 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 194^2 ∧ 194^2 < q ∧ q - p < 194 :=
  ⟨37633, 37643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c195 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 195^2 ∧ 195^2 < q ∧ q - p < 195 :=
  ⟨38011, 38039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c196 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 196^2 ∧ 196^2 < q ∧ q - p < 196 :=
  ⟨38393, 38431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c197 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 197^2 ∧ 197^2 < q ∧ q - p < 197 :=
  ⟨38803, 38821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c198 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 198^2 ∧ 198^2 < q ∧ q - p < 198 :=
  ⟨39199, 39209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c199 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 199^2 ∧ 199^2 < q ∧ q - p < 199 :=
  ⟨39581, 39607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c200 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 200^2 ∧ 200^2 < q ∧ q - p < 200 :=
  ⟨39989, 40009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c201 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 201^2 ∧ 201^2 < q ∧ q - p < 201 :=
  ⟨40387, 40423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c202 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 202^2 ∧ 202^2 < q ∧ q - p < 202 :=
  ⟨40801, 40813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c203 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 203^2 ∧ 203^2 < q ∧ q - p < 203 :=
  ⟨41203, 41213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c204 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 204^2 ∧ 204^2 < q ∧ q - p < 204 :=
  ⟨41611, 41617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c205 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 205^2 ∧ 205^2 < q ∧ q - p < 205 :=
  ⟨42023, 42043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c206 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 206^2 ∧ 206^2 < q ∧ q - p < 206 :=
  ⟨42433, 42437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c207 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 207^2 ∧ 207^2 < q ∧ q - p < 207 :=
  ⟨42841, 42853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c208 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 208^2 ∧ 208^2 < q ∧ q - p < 208 :=
  ⟨43261, 43271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c209 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 209^2 ∧ 209^2 < q ∧ q - p < 209 :=
  ⟨43669, 43691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c210 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 210^2 ∧ 210^2 < q ∧ q - p < 210 :=
  ⟨44089, 44101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c211 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 211^2 ∧ 211^2 < q ∧ q - p < 211 :=
  ⟨44519, 44531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c212 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 212^2 ∧ 212^2 < q ∧ q - p < 212 :=
  ⟨44939, 44953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c213 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 213^2 ∧ 213^2 < q ∧ q - p < 213 :=
  ⟨45361, 45377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c214 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 214^2 ∧ 214^2 < q ∧ q - p < 214 :=
  ⟨45779, 45817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c215 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 215^2 ∧ 215^2 < q ∧ q - p < 215 :=
  ⟨46219, 46229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c216 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 216^2 ∧ 216^2 < q ∧ q - p < 216 :=
  ⟨46649, 46663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c217 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 217^2 ∧ 217^2 < q ∧ q - p < 217 :=
  ⟨47087, 47093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c218 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 218^2 ∧ 218^2 < q ∧ q - p < 218 :=
  ⟨47521, 47527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c219 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 219^2 ∧ 219^2 < q ∧ q - p < 219 :=
  ⟨47951, 47963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c220 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 220^2 ∧ 220^2 < q ∧ q - p < 220 :=
  ⟨48397, 48407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c221 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 221^2 ∧ 221^2 < q ∧ q - p < 221 :=
  ⟨48823, 48847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c222 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 222^2 ∧ 222^2 < q ∧ q - p < 222 :=
  ⟨49279, 49297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c223 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 223^2 ∧ 223^2 < q ∧ q - p < 223 :=
  ⟨49727, 49739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c224 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 224^2 ∧ 224^2 < q ∧ q - p < 224 :=
  ⟨50159, 50177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c225 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 225^2 ∧ 225^2 < q ∧ q - p < 225 :=
  ⟨50599, 50627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c226 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 226^2 ∧ 226^2 < q ∧ q - p < 226 :=
  ⟨51071, 51109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c227 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 227^2 ∧ 227^2 < q ∧ q - p < 227 :=
  ⟨51521, 51539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c228 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 228^2 ∧ 228^2 < q ∧ q - p < 228 :=
  ⟨51977, 51991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c229 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 229^2 ∧ 229^2 < q ∧ q - p < 229 :=
  ⟨52433, 52453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c230 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 230^2 ∧ 230^2 < q ∧ q - p < 230 :=
  ⟨52889, 52901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c231 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 231^2 ∧ 231^2 < q ∧ q - p < 231 :=
  ⟨53359, 53377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c232 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 232^2 ∧ 232^2 < q ∧ q - p < 232 :=
  ⟨53819, 53831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c233 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 233^2 ∧ 233^2 < q ∧ q - p < 233 :=
  ⟨54287, 54293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c234 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 234^2 ∧ 234^2 < q ∧ q - p < 234 :=
  ⟨54751, 54767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c235 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 235^2 ∧ 235^2 < q ∧ q - p < 235 :=
  ⟨55219, 55229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c236 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 236^2 ∧ 236^2 < q ∧ q - p < 236 :=
  ⟨55691, 55697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c237 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 237^2 ∧ 237^2 < q ∧ q - p < 237 :=
  ⟨56167, 56171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c238 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 238^2 ∧ 238^2 < q ∧ q - p < 238 :=
  ⟨56633, 56659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c239 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 239^2 ∧ 239^2 < q ∧ q - p < 239 :=
  ⟨57119, 57131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c240 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 240^2 ∧ 240^2 < q ∧ q - p < 240 :=
  ⟨57593, 57601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c241 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 241^2 ∧ 241^2 < q ∧ q - p < 241 :=
  ⟨58073, 58099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c242 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 242^2 ∧ 242^2 < q ∧ q - p < 242 :=
  ⟨58549, 58567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c243 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 243^2 ∧ 243^2 < q ∧ q - p < 243 :=
  ⟨59029, 59051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c244 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 244^2 ∧ 244^2 < q ∧ q - p < 244 :=
  ⟨59513, 59539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c245 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 245^2 ∧ 245^2 < q ∧ q - p < 245 :=
  ⟨60017, 60029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c246 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 246^2 ∧ 246^2 < q ∧ q - p < 246 :=
  ⟨60509, 60521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c247 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 247^2 ∧ 247^2 < q ∧ q - p < 247 :=
  ⟨61007, 61027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c248 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 248^2 ∧ 248^2 < q ∧ q - p < 248 :=
  ⟨61493, 61507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c249 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 249^2 ∧ 249^2 < q ∧ q - p < 249 :=
  ⟨61991, 62003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c250 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 250^2 ∧ 250^2 < q ∧ q - p < 250 :=
  ⟨62497, 62501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c251 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 251^2 ∧ 251^2 < q ∧ q - p < 251 :=
  ⟨62989, 63029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c252 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 252^2 ∧ 252^2 < q ∧ q - p < 252 :=
  ⟨63499, 63521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c253 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 253^2 ∧ 253^2 < q ∧ q - p < 253 :=
  ⟨64007, 64013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c254 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 254^2 ∧ 254^2 < q ∧ q - p < 254 :=
  ⟨64513, 64553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c255 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 255^2 ∧ 255^2 < q ∧ q - p < 255 :=
  ⟨65011, 65027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c256 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 256^2 ∧ 256^2 < q ∧ q - p < 256 :=
  ⟨65521, 65537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c257 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 257^2 ∧ 257^2 < q ∧ q - p < 257 :=
  ⟨66047, 66067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c258 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 258^2 ∧ 258^2 < q ∧ q - p < 258 :=
  ⟨66553, 66569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c259 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 259^2 ∧ 259^2 < q ∧ q - p < 259 :=
  ⟨67079, 67103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c260 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 260^2 ∧ 260^2 < q ∧ q - p < 260 :=
  ⟨67589, 67601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c261 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 261^2 ∧ 261^2 < q ∧ q - p < 261 :=
  ⟨68113, 68141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c262 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 262^2 ∧ 262^2 < q ∧ q - p < 262 :=
  ⟨68639, 68659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c263 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 263^2 ∧ 263^2 < q ∧ q - p < 263 :=
  ⟨69163, 69191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c264 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 264^2 ∧ 264^2 < q ∧ q - p < 264 :=
  ⟨69691, 69697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c265 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 265^2 ∧ 265^2 < q ∧ q - p < 265 :=
  ⟨70223, 70229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c266 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 266^2 ∧ 266^2 < q ∧ q - p < 266 :=
  ⟨70753, 70769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c267 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 267^2 ∧ 267^2 < q ∧ q - p < 267 :=
  ⟨71287, 71293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c268 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 268^2 ∧ 268^2 < q ∧ q - p < 268 :=
  ⟨71821, 71837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c269 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 269^2 ∧ 269^2 < q ∧ q - p < 269 :=
  ⟨72353, 72367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c270 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 270^2 ∧ 270^2 < q ∧ q - p < 270 :=
  ⟨72893, 72901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c271 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 271^2 ∧ 271^2 < q ∧ q - p < 271 :=
  ⟨73433, 73453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c272 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 272^2 ∧ 272^2 < q ∧ q - p < 272 :=
  ⟨73973, 73999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c273 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 273^2 ∧ 273^2 < q ∧ q - p < 273 :=
  ⟨74527, 74531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c274 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 274^2 ∧ 274^2 < q ∧ q - p < 274 :=
  ⟨75041, 75079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c275 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 275^2 ∧ 275^2 < q ∧ q - p < 275 :=
  ⟨75619, 75629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c276 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 276^2 ∧ 276^2 < q ∧ q - p < 276 :=
  ⟨76163, 76207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c277 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 277^2 ∧ 277^2 < q ∧ q - p < 277 :=
  ⟨76717, 76733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c278 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 278^2 ∧ 278^2 < q ∧ q - p < 278 :=
  ⟨77279, 77291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c279 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 279^2 ∧ 279^2 < q ∧ q - p < 279 :=
  ⟨77839, 77849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c280 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 280^2 ∧ 280^2 < q ∧ q - p < 280 :=
  ⟨78367, 78401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c281 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 281^2 ∧ 281^2 < q ∧ q - p < 281 :=
  ⟨78941, 78977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c282 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 282^2 ∧ 282^2 < q ∧ q - p < 282 :=
  ⟨79493, 79531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c283 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 283^2 ∧ 283^2 < q ∧ q - p < 283 :=
  ⟨80077, 80107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c284 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 284^2 ∧ 284^2 < q ∧ q - p < 284 :=
  ⟨80651, 80657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c285 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 285^2 ∧ 285^2 < q ∧ q - p < 285 :=
  ⟨81223, 81233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c286 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 286^2 ∧ 286^2 < q ∧ q - p < 286 :=
  ⟨81773, 81799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c287 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 287^2 ∧ 287^2 < q ∧ q - p < 287 :=
  ⟨82361, 82373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c288 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 288^2 ∧ 288^2 < q ∧ q - p < 288 :=
  ⟨82939, 82963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c289 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 289^2 ∧ 289^2 < q ∧ q - p < 289 :=
  ⟨83497, 83537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c290 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 290^2 ∧ 290^2 < q ∧ q - p < 290 :=
  ⟨84089, 84121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c291 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 291^2 ∧ 291^2 < q ∧ q - p < 291 :=
  ⟨84673, 84691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c292 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 292^2 ∧ 292^2 < q ∧ q - p < 292 :=
  ⟨85259, 85297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c293 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 293^2 ∧ 293^2 < q ∧ q - p < 293 :=
  ⟨85847, 85853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c294 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 294^2 ∧ 294^2 < q ∧ q - p < 294 :=
  ⟨86423, 86441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c295 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 295^2 ∧ 295^2 < q ∧ q - p < 295 :=
  ⟨87013, 87037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c296 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 296^2 ∧ 296^2 < q ∧ q - p < 296 :=
  ⟨87613, 87623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c297 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 297^2 ∧ 297^2 < q ∧ q - p < 297 :=
  ⟨88177, 88211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c298 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 298^2 ∧ 298^2 < q ∧ q - p < 298 :=
  ⟨88801, 88807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c299 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 299^2 ∧ 299^2 < q ∧ q - p < 299 :=
  ⟨89399, 89413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c300 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 300^2 ∧ 300^2 < q ∧ q - p < 300 :=
  ⟨89989, 90001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c301 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 301^2 ∧ 301^2 < q ∧ q - p < 301 :=
  ⟨90599, 90617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c302 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 302^2 ∧ 302^2 < q ∧ q - p < 302 :=
  ⟨91199, 91229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c303 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 303^2 ∧ 303^2 < q ∧ q - p < 303 :=
  ⟨91807, 91811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c304 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 304^2 ∧ 304^2 < q ∧ q - p < 304 :=
  ⟨92413, 92419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c305 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 305^2 ∧ 305^2 < q ∧ q - p < 305 :=
  ⟨93001, 93047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c306 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 306^2 ∧ 306^2 < q ∧ q - p < 306 :=
  ⟨93629, 93637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c307 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 307^2 ∧ 307^2 < q ∧ q - p < 307 :=
  ⟨94229, 94253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c308 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 308^2 ∧ 308^2 < q ∧ q - p < 308 :=
  ⟨94849, 94873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c309 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 309^2 ∧ 309^2 < q ∧ q - p < 309 :=
  ⟨95479, 95483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c310 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 310^2 ∧ 310^2 < q ∧ q - p < 310 :=
  ⟨96097, 96137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c311 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 311^2 ∧ 311^2 < q ∧ q - p < 311 :=
  ⟨96703, 96731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c312 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 312^2 ∧ 312^2 < q ∧ q - p < 312 :=
  ⟨97327, 97367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c313 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 313^2 ∧ 313^2 < q ∧ q - p < 313 :=
  ⟨97967, 97973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c314 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 314^2 ∧ 314^2 < q ∧ q - p < 314 :=
  ⟨98573, 98597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c315 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 315^2 ∧ 315^2 < q ∧ q - p < 315 :=
  ⟨99223, 99233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c316 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 316^2 ∧ 316^2 < q ∧ q - p < 316 :=
  ⟨99839, 99859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c317 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 317^2 ∧ 317^2 < q ∧ q - p < 317 :=
  ⟨100483, 100493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c318 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 318^2 ∧ 318^2 < q ∧ q - p < 318 :=
  ⟨101119, 101141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c319 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 319^2 ∧ 319^2 < q ∧ q - p < 319 :=
  ⟨101749, 101771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c320 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 320^2 ∧ 320^2 < q ∧ q - p < 320 :=
  ⟨102397, 102407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c321 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 321^2 ∧ 321^2 < q ∧ q - p < 321 :=
  ⟨103007, 103043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c322 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 322^2 ∧ 322^2 < q ∧ q - p < 322 :=
  ⟨103681, 103687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c323 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 323^2 ∧ 323^2 < q ∧ q - p < 323 :=
  ⟨104327, 104347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c324 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 324^2 ∧ 324^2 < q ∧ q - p < 324 :=
  ⟨104971, 104987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c325 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 325^2 ∧ 325^2 < q ∧ q - p < 325 :=
  ⟨105619, 105649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c326 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 326^2 ∧ 326^2 < q ∧ q - p < 326 :=
  ⟨106273, 106277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c327 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 327^2 ∧ 327^2 < q ∧ q - p < 327 :=
  ⟨106921, 106937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c328 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 328^2 ∧ 328^2 < q ∧ q - p < 328 :=
  ⟨107581, 107599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c329 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 329^2 ∧ 329^2 < q ∧ q - p < 329 :=
  ⟨108233, 108247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c330 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 330^2 ∧ 330^2 < q ∧ q - p < 330 :=
  ⟨108893, 108907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c331 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 331^2 ∧ 331^2 < q ∧ q - p < 331 :=
  ⟨109547, 109567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c332 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 332^2 ∧ 332^2 < q ∧ q - p < 332 :=
  ⟨110221, 110233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c333 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 333^2 ∧ 333^2 < q ∧ q - p < 333 :=
  ⟨110881, 110899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c334 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 334^2 ∧ 334^2 < q ∧ q - p < 334 :=
  ⟨111539, 111577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c335 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 335^2 ∧ 335^2 < q ∧ q - p < 335 :=
  ⟨112223, 112237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c336 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 336^2 ∧ 336^2 < q ∧ q - p < 336 :=
  ⟨112877, 112901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c337 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 337^2 ∧ 337^2 < q ∧ q - p < 337 :=
  ⟨113567, 113591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c338 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 338^2 ∧ 338^2 < q ∧ q - p < 338 :=
  ⟨114229, 114259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c339 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 339^2 ∧ 339^2 < q ∧ q - p < 339 :=
  ⟨114913, 114941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c340 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 340^2 ∧ 340^2 < q ∧ q - p < 340 :=
  ⟨115597, 115601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c341 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 341^2 ∧ 341^2 < q ∧ q - p < 341 :=
  ⟨116279, 116293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c342 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 342^2 ∧ 342^2 < q ∧ q - p < 342 :=
  ⟨116959, 116969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c343 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 343^2 ∧ 343^2 < q ∧ q - p < 343 :=
  ⟨117643, 117659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c344 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 344^2 ∧ 344^2 < q ∧ q - p < 344 :=
  ⟨118297, 118343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c345 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 345^2 ∧ 345^2 < q ∧ q - p < 345 :=
  ⟨118973, 119027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c346 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 346^2 ∧ 346^2 < q ∧ q - p < 346 :=
  ⟨119701, 119723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c347 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 347^2 ∧ 347^2 < q ∧ q - p < 347 :=
  ⟨120401, 120413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c348 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 348^2 ∧ 348^2 < q ∧ q - p < 348 :=
  ⟨121081, 121123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c349 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 349^2 ∧ 349^2 < q ∧ q - p < 349 :=
  ⟨121789, 121843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c350 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 350^2 ∧ 350^2 < q ∧ q - p < 350 :=
  ⟨122497, 122501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c351 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 351^2 ∧ 351^2 < q ∧ q - p < 351 :=
  ⟨123191, 123203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c352 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 352^2 ∧ 352^2 < q ∧ q - p < 352 :=
  ⟨123887, 123911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c353 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 353^2 ∧ 353^2 < q ∧ q - p < 353 :=
  ⟨124601, 124633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c354 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 354^2 ∧ 354^2 < q ∧ q - p < 354 :=
  ⟨125311, 125329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c355 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 355^2 ∧ 355^2 < q ∧ q - p < 355 :=
  ⟨126023, 126031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c356 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 356^2 ∧ 356^2 < q ∧ q - p < 356 :=
  ⟨126733, 126739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c357 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 357^2 ∧ 357^2 < q ∧ q - p < 357 :=
  ⟨127447, 127453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c358 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 358^2 ∧ 358^2 < q ∧ q - p < 358 :=
  ⟨128159, 128173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c359 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 359^2 ∧ 359^2 < q ∧ q - p < 359 :=
  ⟨128879, 128903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c360 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 360^2 ∧ 360^2 < q ∧ q - p < 360 :=
  ⟨129593, 129607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c361 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 361^2 ∧ 361^2 < q ∧ q - p < 361 :=
  ⟨130307, 130337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c362 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 362^2 ∧ 362^2 < q ∧ q - p < 362 :=
  ⟨131041, 131059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c363 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 363^2 ∧ 363^2 < q ∧ q - p < 363 :=
  ⟨131759, 131771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c364 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 364^2 ∧ 364^2 < q ∧ q - p < 364 :=
  ⟨132491, 132499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c365 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 365^2 ∧ 365^2 < q ∧ q - p < 365 :=
  ⟨133213, 133241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c366 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 366^2 ∧ 366^2 < q ∧ q - p < 366 :=
  ⟨133949, 133963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c367 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 367^2 ∧ 367^2 < q ∧ q - p < 367 :=
  ⟨134683, 134699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c368 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 368^2 ∧ 368^2 < q ∧ q - p < 368 :=
  ⟨135409, 135427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c369 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 369^2 ∧ 369^2 < q ∧ q - p < 369 :=
  ⟨136139, 136163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c370 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 370^2 ∧ 370^2 < q ∧ q - p < 370 :=
  ⟨136897, 136943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c371 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 371^2 ∧ 371^2 < q ∧ q - p < 371 :=
  ⟨137639, 137653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c372 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 372^2 ∧ 372^2 < q ∧ q - p < 372 :=
  ⟨138373, 138389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c373 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 373^2 ∧ 373^2 < q ∧ q - p < 373 :=
  ⟨139123, 139133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c374 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 374^2 ∧ 374^2 < q ∧ q - p < 374 :=
  ⟨139871, 139883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c375 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 375^2 ∧ 375^2 < q ∧ q - p < 375 :=
  ⟨140617, 140627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c376 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 376^2 ∧ 376^2 < q ∧ q - p < 376 :=
  ⟨141371, 141397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c377 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 377^2 ∧ 377^2 < q ∧ q - p < 377 :=
  ⟨142123, 142151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c378 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 378^2 ∧ 378^2 < q ∧ q - p < 378 :=
  ⟨142873, 142897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c379 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 379^2 ∧ 379^2 < q ∧ q - p < 379 :=
  ⟨143629, 143651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c380 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 380^2 ∧ 380^2 < q ∧ q - p < 380 :=
  ⟨144383, 144407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c381 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 381^2 ∧ 381^2 < q ∧ q - p < 381 :=
  ⟨145139, 145177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c382 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 382^2 ∧ 382^2 < q ∧ q - p < 382 :=
  ⟨145903, 145931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c383 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 383^2 ∧ 383^2 < q ∧ q - p < 383 :=
  ⟨146683, 146701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c384 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 384^2 ∧ 384^2 < q ∧ q - p < 384 :=
  ⟨147451, 147457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c385 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 385^2 ∧ 385^2 < q ∧ q - p < 385 :=
  ⟨148207, 148229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c386 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 386^2 ∧ 386^2 < q ∧ q - p < 386 :=
  ⟨148991, 148997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c387 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 387^2 ∧ 387^2 < q ∧ q - p < 387 :=
  ⟨149767, 149771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c388 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 388^2 ∧ 388^2 < q ∧ q - p < 388 :=
  ⟨150533, 150551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c389 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 389^2 ∧ 389^2 < q ∧ q - p < 389 :=
  ⟨151303, 151337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c390 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 390^2 ∧ 390^2 < q ∧ q - p < 390 :=
  ⟨152093, 152111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c391 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 391^2 ∧ 391^2 < q ∧ q - p < 391 :=
  ⟨152879, 152897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c392 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 392^2 ∧ 392^2 < q ∧ q - p < 392 :=
  ⟨153649, 153689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c393 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 393^2 ∧ 393^2 < q ∧ q - p < 393 :=
  ⟨154439, 154459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c394 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 394^2 ∧ 394^2 < q ∧ q - p < 394 :=
  ⟨155231, 155251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c395 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 395^2 ∧ 395^2 < q ∧ q - p < 395 :=
  ⟨156019, 156041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c396 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 396^2 ∧ 396^2 < q ∧ q - p < 396 :=
  ⟨156799, 156817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c397 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 397^2 ∧ 397^2 < q ∧ q - p < 397 :=
  ⟨157579, 157627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c398 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 398^2 ∧ 398^2 < q ∧ q - p < 398 :=
  ⟨158393, 158407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c399 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 399^2 ∧ 399^2 < q ∧ q - p < 399 :=
  ⟨159199, 159209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c400 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 400^2 ∧ 400^2 < q ∧ q - p < 400 :=
  ⟨159979, 160001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c401 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 401^2 ∧ 401^2 < q ∧ q - p < 401 :=
  ⟨160789, 160807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c402 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 402^2 ∧ 402^2 < q ∧ q - p < 402 :=
  ⟨161599, 161611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c403 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 403^2 ∧ 403^2 < q ∧ q - p < 403 :=
  ⟨162391, 162413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c404 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 404^2 ∧ 404^2 < q ∧ q - p < 404 :=
  ⟨163211, 163223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c405 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 405^2 ∧ 405^2 < q ∧ q - p < 405 :=
  ⟨164023, 164039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c406 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 406^2 ∧ 406^2 < q ∧ q - p < 406 :=
  ⟨164831, 164837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c407 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 407^2 ∧ 407^2 < q ∧ q - p < 407 :=
  ⟨165617, 165653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c408 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 408^2 ∧ 408^2 < q ∧ q - p < 408 :=
  ⟨166457, 166471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c409 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 409^2 ∧ 409^2 < q ∧ q - p < 409 :=
  ⟨167269, 167309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c410 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 410^2 ∧ 410^2 < q ∧ q - p < 410 :=
  ⟨168089, 168109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c411 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 411^2 ∧ 411^2 < q ∧ q - p < 411 :=
  ⟨168913, 168937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c412 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 412^2 ∧ 412^2 < q ∧ q - p < 412 :=
  ⟨169733, 169751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c413 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 413^2 ∧ 413^2 < q ∧ q - p < 413 :=
  ⟨170557, 170579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c414 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 414^2 ∧ 414^2 < q ∧ q - p < 414 :=
  ⟨171383, 171401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c415 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 415^2 ∧ 415^2 < q ∧ q - p < 415 :=
  ⟨172223, 172243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c416 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 416^2 ∧ 416^2 < q ∧ q - p < 416 :=
  ⟨173053, 173059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c417 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 417^2 ∧ 417^2 < q ∧ q - p < 417 :=
  ⟨173867, 173891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c418 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 418^2 ∧ 418^2 < q ∧ q - p < 418 :=
  ⟨174721, 174737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c419 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 419^2 ∧ 419^2 < q ∧ q - p < 419 :=
  ⟨175543, 175573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c420 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 420^2 ∧ 420^2 < q ∧ q - p < 420 :=
  ⟨176389, 176401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c421 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 421^2 ∧ 421^2 < q ∧ q - p < 421 :=
  ⟨177239, 177257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c422 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 422^2 ∧ 422^2 < q ∧ q - p < 422 :=
  ⟨178069, 178091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c423 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 423^2 ∧ 423^2 < q ∧ q - p < 423 :=
  ⟨178921, 178931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c424 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 424^2 ∧ 424^2 < q ∧ q - p < 424 :=
  ⟨179749, 179779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c425 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 425^2 ∧ 425^2 < q ∧ q - p < 425 :=
  ⟨180623, 180629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c426 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 426^2 ∧ 426^2 < q ∧ q - p < 426 :=
  ⟨181459, 181499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c427 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 427^2 ∧ 427^2 < q ∧ q - p < 427 :=
  ⟨182309, 182333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c428 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 428^2 ∧ 428^2 < q ∧ q - p < 428 :=
  ⟨183167, 183191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c429 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 429^2 ∧ 429^2 < q ∧ q - p < 429 :=
  ⟨184039, 184043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c430 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 430^2 ∧ 430^2 < q ∧ q - p < 430 :=
  ⟨184879, 184901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c431 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 431^2 ∧ 431^2 < q ∧ q - p < 431 :=
  ⟨185753, 185767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c432 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 432^2 ∧ 432^2 < q ∧ q - p < 432 :=
  ⟨186619, 186629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c433 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 433^2 ∧ 433^2 < q ∧ q - p < 433 :=
  ⟨187477, 187507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c434 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 434^2 ∧ 434^2 < q ∧ q - p < 434 :=
  ⟨188351, 188359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c435 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 435^2 ∧ 435^2 < q ∧ q - p < 435 :=
  ⟨189223, 189229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c436 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 436^2 ∧ 436^2 < q ∧ q - p < 436 :=
  ⟨190093, 190097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c437 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 437^2 ∧ 437^2 < q ∧ q - p < 437 :=
  ⟨190921, 190979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c438 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 438^2 ∧ 438^2 < q ∧ q - p < 438 :=
  ⟨191837, 191861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c439 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 439^2 ∧ 439^2 < q ∧ q - p < 439 :=
  ⟨192697, 192737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c440 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 440^2 ∧ 440^2 < q ∧ q - p < 440 :=
  ⟨193597, 193601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c441 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 441^2 ∧ 441^2 < q ∧ q - p < 441 :=
  ⟨194479, 194483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c442 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 442^2 ∧ 442^2 < q ∧ q - p < 442 :=
  ⟨195359, 195389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c443 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 443^2 ∧ 443^2 < q ∧ q - p < 443 :=
  ⟨196247, 196271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c444 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 444^2 ∧ 444^2 < q ∧ q - p < 444 :=
  ⟨197123, 197137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c445 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 445^2 ∧ 445^2 < q ∧ q - p < 445 :=
  ⟨198017, 198031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c446 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 446^2 ∧ 446^2 < q ∧ q - p < 446 :=
  ⟨198901, 198929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c447 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 447^2 ∧ 447^2 < q ∧ q - p < 447 :=
  ⟨199807, 199811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c448 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 448^2 ∧ 448^2 < q ∧ q - p < 448 :=
  ⟨200699, 200713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c449 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 449^2 ∧ 449^2 < q ∧ q - p < 449 :=
  ⟨201599, 201611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c450 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 450^2 ∧ 450^2 < q ∧ q - p < 450 :=
  ⟨202493, 202519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c451 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 451^2 ∧ 451^2 < q ∧ q - p < 451 :=
  ⟨203393, 203417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c452 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 452^2 ∧ 452^2 < q ∧ q - p < 452 :=
  ⟨204301, 204311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c453 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 453^2 ∧ 453^2 < q ∧ q - p < 453 :=
  ⟨205201, 205211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c454 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 454^2 ∧ 454^2 < q ∧ q - p < 454 :=
  ⟨206083, 206123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c455 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 455^2 ∧ 455^2 < q ∧ q - p < 455 :=
  ⟨207017, 207029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c456 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 456^2 ∧ 456^2 < q ∧ q - p < 456 :=
  ⟨207931, 207941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c457 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 457^2 ∧ 457^2 < q ∧ q - p < 457 :=
  ⟨208843, 208877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c458 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 458^2 ∧ 458^2 < q ∧ q - p < 458 :=
  ⟨209743, 209767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c459 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 459^2 ∧ 459^2 < q ∧ q - p < 459 :=
  ⟨210671, 210709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c460 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 460^2 ∧ 460^2 < q ∧ q - p < 460 :=
  ⟨211597, 211619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c461 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 461^2 ∧ 461^2 < q ∧ q - p < 461 :=
  ⟨212507, 212557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c462 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 462^2 ∧ 462^2 < q ∧ q - p < 462 :=
  ⟨213407, 213449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c463 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 463^2 ∧ 463^2 < q ∧ q - p < 463 :=
  ⟨214363, 214373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c464 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 464^2 ∧ 464^2 < q ∧ q - p < 464 :=
  ⟨215279, 215297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c465 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 465^2 ∧ 465^2 < q ∧ q - p < 465 :=
  ⟨216217, 216233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c466 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 466^2 ∧ 466^2 < q ∧ q - p < 466 :=
  ⟨217121, 217157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c467 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 467^2 ∧ 467^2 < q ∧ q - p < 467 :=
  ⟨218087, 218107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c468 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 468^2 ∧ 468^2 < q ∧ q - p < 468 :=
  ⟨219019, 219031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c469 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 469^2 ∧ 469^2 < q ∧ q - p < 469 :=
  ⟨219959, 219971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c470 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 470^2 ∧ 470^2 < q ∧ q - p < 470 :=
  ⟨220897, 220901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c471 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 471^2 ∧ 471^2 < q ∧ q - p < 471 :=
  ⟨221831, 221849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c472 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 472^2 ∧ 472^2 < q ∧ q - p < 472 :=
  ⟨222779, 222787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c473 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 473^2 ∧ 473^2 < q ∧ q - p < 473 :=
  ⟨223711, 223747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c474 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 474^2 ∧ 474^2 < q ∧ q - p < 474 :=
  ⟨224669, 224677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c475 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 475^2 ∧ 475^2 < q ∧ q - p < 475 :=
  ⟨225619, 225629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c476 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 476^2 ∧ 476^2 < q ∧ q - p < 476 :=
  ⟨226571, 226601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c477 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 477^2 ∧ 477^2 < q ∧ q - p < 477 :=
  ⟨227519, 227531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c478 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 478^2 ∧ 478^2 < q ∧ q - p < 478 :=
  ⟨228479, 228509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c479 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 479^2 ∧ 479^2 < q ∧ q - p < 479 :=
  ⟨229433, 229459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c480 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 480^2 ∧ 480^2 < q ∧ q - p < 480 :=
  ⟨230393, 230431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c481 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 481^2 ∧ 481^2 < q ∧ q - p < 481 :=
  ⟨231359, 231367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c482 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 482^2 ∧ 482^2 < q ∧ q - p < 482 :=
  ⟨232307, 232333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c483 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 483^2 ∧ 483^2 < q ∧ q - p < 483 :=
  ⟨233279, 233293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c484 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 484^2 ∧ 484^2 < q ∧ q - p < 484 :=
  ⟨234239, 234259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c485 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 485^2 ∧ 485^2 < q ∧ q - p < 485 :=
  ⟨235211, 235231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c486 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 486^2 ∧ 486^2 < q ∧ q - p < 486 :=
  ⟨236167, 236207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c487 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 487^2 ∧ 487^2 < q ∧ q - p < 487 :=
  ⟨237163, 237173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c488 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 488^2 ∧ 488^2 < q ∧ q - p < 488 :=
  ⟨238141, 238151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c489 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 489^2 ∧ 489^2 < q ∧ q - p < 489 :=
  ⟨239119, 239137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c490 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 490^2 ∧ 490^2 < q ∧ q - p < 490 :=
  ⟨240089, 240101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c491 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 491^2 ∧ 491^2 < q ∧ q - p < 491 :=
  ⟨241079, 241093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c492 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 492^2 ∧ 492^2 < q ∧ q - p < 492 :=
  ⟨242059, 242069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c493 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 493^2 ∧ 493^2 < q ∧ q - p < 493 :=
  ⟨243031, 243073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c494 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 494^2 ∧ 494^2 < q ∧ q - p < 494 :=
  ⟨244033, 244043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c495 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 495^2 ∧ 495^2 < q ∧ q - p < 495 :=
  ⟨245023, 245029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c496 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 496^2 ∧ 496^2 < q ∧ q - p < 496 :=
  ⟨246011, 246017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c497 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 497^2 ∧ 497^2 < q ∧ q - p < 497 :=
  ⟨247007, 247031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c498 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 498^2 ∧ 498^2 < q ∧ q - p < 498 :=
  ⟨247999, 248021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c499 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 499^2 ∧ 499^2 < q ∧ q - p < 499 :=
  ⟨248987, 249017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c500 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 500^2 ∧ 500^2 < q ∧ q - p < 500 :=
  ⟨249989, 250007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c501 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 501^2 ∧ 501^2 < q ∧ q - p < 501 :=
  ⟨250993, 251003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c502 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 502^2 ∧ 502^2 < q ∧ q - p < 502 :=
  ⟨252001, 252013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c503 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 503^2 ∧ 503^2 < q ∧ q - p < 503 :=
  ⟨253003, 253013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c504 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 504^2 ∧ 504^2 < q ∧ q - p < 504 :=
  ⟨254003, 254021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c505 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 505^2 ∧ 505^2 < q ∧ q - p < 505 :=
  ⟨255023, 255043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c506 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 506^2 ∧ 506^2 < q ∧ q - p < 506 :=
  ⟨256033, 256049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c507 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 507^2 ∧ 507^2 < q ∧ q - p < 507 :=
  ⟨257017, 257053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c508 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 508^2 ∧ 508^2 < q ∧ q - p < 508 :=
  ⟨258061, 258067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c509 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 509^2 ∧ 509^2 < q ∧ q - p < 509 :=
  ⟨259033, 259099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c510 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 510^2 ∧ 510^2 < q ∧ q - p < 510 :=
  ⟨260089, 260111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c511 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 511^2 ∧ 511^2 < q ∧ q - p < 511 :=
  ⟨261101, 261127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c512 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 512^2 ∧ 512^2 < q ∧ q - p < 512 :=
  ⟨262139, 262147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c513 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 513^2 ∧ 513^2 < q ∧ q - p < 513 :=
  ⟨263167, 263171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c514 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 514^2 ∧ 514^2 < q ∧ q - p < 514 :=
  ⟨264179, 264211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c515 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 515^2 ∧ 515^2 < q ∧ q - p < 515 :=
  ⟨265207, 265231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c516 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 516^2 ∧ 516^2 < q ∧ q - p < 516 :=
  ⟨266239, 266261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c517 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 517^2 ∧ 517^2 < q ∧ q - p < 517 :=
  ⟨267277, 267299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c518 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 518^2 ∧ 518^2 < q ∧ q - p < 518 :=
  ⟨268297, 268343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c519 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 519^2 ∧ 519^2 < q ∧ q - p < 519 :=
  ⟨269351, 269377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c520 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 520^2 ∧ 520^2 < q ∧ q - p < 520 :=
  ⟨270379, 270407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c521 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 521^2 ∧ 521^2 < q ∧ q - p < 521 :=
  ⟨271429, 271451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c522 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 522^2 ∧ 522^2 < q ∧ q - p < 522 :=
  ⟨272477, 272507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c523 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 523^2 ∧ 523^2 < q ∧ q - p < 523 :=
  ⟨273527, 273551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c524 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 524^2 ∧ 524^2 < q ∧ q - p < 524 :=
  ⟨274529, 274579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c525 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 525^2 ∧ 525^2 < q ∧ q - p < 525 :=
  ⟨275623, 275641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c526 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 526^2 ∧ 526^2 < q ∧ q - p < 526 :=
  ⟨276673, 276707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c527 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 527^2 ∧ 527^2 < q ∧ q - p < 527 :=
  ⟨277703, 277741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c528 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 528^2 ∧ 528^2 < q ∧ q - p < 528 :=
  ⟨278767, 278801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c529 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 529^2 ∧ 529^2 < q ∧ q - p < 529 :=
  ⟨279823, 279847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c530 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 530^2 ∧ 530^2 < q ∧ q - p < 530 :=
  ⟨280897, 280909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c531 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 531^2 ∧ 531^2 < q ∧ q - p < 531 :=
  ⟨281959, 281971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c532 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 532^2 ∧ 532^2 < q ∧ q - p < 532 :=
  ⟨283009, 283027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c533 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 533^2 ∧ 533^2 < q ∧ q - p < 533 :=
  ⟨284083, 284093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c534 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 534^2 ∧ 534^2 < q ∧ q - p < 534 :=
  ⟨285151, 285161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c535 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 535^2 ∧ 535^2 < q ∧ q - p < 535 :=
  ⟨286199, 286243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c536 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 536^2 ∧ 536^2 < q ∧ q - p < 536 :=
  ⟨287291, 287297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c537 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 537^2 ∧ 537^2 < q ∧ q - p < 537 :=
  ⟨288361, 288383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c538 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 538^2 ∧ 538^2 < q ∧ q - p < 538 :=
  ⟨289439, 289453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c539 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 539^2 ∧ 539^2 < q ∧ q - p < 539 :=
  ⟨290509, 290527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c540 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 540^2 ∧ 540^2 < q ∧ q - p < 540 :=
  ⟨291569, 291619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c541 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 541^2 ∧ 541^2 < q ∧ q - p < 541 :=
  ⟨292679, 292693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c542 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 542^2 ∧ 542^2 < q ∧ q - p < 542 :=
  ⟨293749, 293767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c543 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 543^2 ∧ 543^2 < q ∧ q - p < 543 :=
  ⟨294829, 294859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c544 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 544^2 ∧ 544^2 < q ∧ q - p < 544 :=
  ⟨295909, 295937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c545 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 545^2 ∧ 545^2 < q ∧ q - p < 545 :=
  ⟨297023, 297049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c546 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 546^2 ∧ 546^2 < q ∧ q - p < 546 :=
  ⟨298099, 298153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c547 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 547^2 ∧ 547^2 < q ∧ q - p < 547 :=
  ⟨299197, 299213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c548 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 548^2 ∧ 548^2 < q ∧ q - p < 548 :=
  ⟨300301, 300317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c549 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 549^2 ∧ 549^2 < q ∧ q - p < 549 :=
  ⟨301381, 301403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c550 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 550^2 ∧ 550^2 < q ∧ q - p < 550 :=
  ⟨302483, 302507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c551 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 551^2 ∧ 551^2 < q ∧ q - p < 551 :=
  ⟨303593, 303613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c552 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 552^2 ∧ 552^2 < q ∧ q - p < 552 :=
  ⟨304687, 304709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c553 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 553^2 ∧ 553^2 < q ∧ q - p < 553 :=
  ⟨305803, 305821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c554 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 554^2 ∧ 554^2 < q ∧ q - p < 554 :=
  ⟨306913, 306919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c555 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 555^2 ∧ 555^2 < q ∧ q - p < 555 :=
  ⟨308017, 308027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c556 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 556^2 ∧ 556^2 < q ∧ q - p < 556 :=
  ⟨309131, 309137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c557 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 557^2 ∧ 557^2 < q ∧ q - p < 557 :=
  ⟨310243, 310273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c558 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 558^2 ∧ 558^2 < q ∧ q - p < 558 :=
  ⟨311359, 311371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c559 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 559^2 ∧ 559^2 < q ∧ q - p < 559 :=
  ⟨312469, 312509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c560 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 560^2 ∧ 560^2 < q ∧ q - p < 560 :=
  ⟨313597, 313603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c561 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 561^2 ∧ 561^2 < q ∧ q - p < 561 :=
  ⟨314719, 314723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c562 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 562^2 ∧ 562^2 < q ∧ q - p < 562 :=
  ⟨315829, 315851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c563 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 563^2 ∧ 563^2 < q ∧ q - p < 563 :=
  ⟨316961, 316991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c564 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 564^2 ∧ 564^2 < q ∧ q - p < 564 :=
  ⟨318077, 318103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c565 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 565^2 ∧ 565^2 < q ∧ q - p < 565 :=
  ⟨319223, 319237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c566 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 566^2 ∧ 566^2 < q ∧ q - p < 566 :=
  ⟨320339, 320377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c567 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 567^2 ∧ 567^2 < q ∧ q - p < 567 :=
  ⟨321469, 321509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c568 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 568^2 ∧ 568^2 < q ∧ q - p < 568 :=
  ⟨322613, 322627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c569 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 569^2 ∧ 569^2 < q ∧ q - p < 569 :=
  ⟨323759, 323767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c570 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 570^2 ∧ 570^2 < q ∧ q - p < 570 :=
  ⟨324893, 324901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c571 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 571^2 ∧ 571^2 < q ∧ q - p < 571 :=
  ⟨326023, 326057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c572 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 572^2 ∧ 572^2 < q ∧ q - p < 572 :=
  ⟨327179, 327193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c573 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 573^2 ∧ 573^2 < q ∧ q - p < 573 :=
  ⟨328327, 328331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c574 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 574^2 ∧ 574^2 < q ∧ q - p < 574 :=
  ⟨329473, 329489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c575 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 575^2 ∧ 575^2 < q ∧ q - p < 575 :=
  ⟨330623, 330641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c576 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 576^2 ∧ 576^2 < q ∧ q - p < 576 :=
  ⟨331769, 331777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c577 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 577^2 ∧ 577^2 < q ∧ q - p < 577 :=
  ⟨332921, 332933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c578 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 578^2 ∧ 578^2 < q ∧ q - p < 578 :=
  ⟨334069, 334093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c579 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 579^2 ∧ 579^2 < q ∧ q - p < 579 :=
  ⟨335221, 335249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c580 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 580^2 ∧ 580^2 < q ∧ q - p < 580 :=
  ⟨336397, 336403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c581 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 581^2 ∧ 581^2 < q ∧ q - p < 581 :=
  ⟨337543, 337583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c582 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 582^2 ∧ 582^2 < q ∧ q - p < 582 :=
  ⟨338717, 338731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c583 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 583^2 ∧ 583^2 < q ∧ q - p < 583 :=
  ⟨339887, 339907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c584 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 584^2 ∧ 584^2 < q ∧ q - p < 584 :=
  ⟨341041, 341057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c585 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 585^2 ∧ 585^2 < q ∧ q - p < 585 :=
  ⟨342211, 342233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c586 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 586^2 ∧ 586^2 < q ∧ q - p < 586 :=
  ⟨343393, 343411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c587 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 587^2 ∧ 587^2 < q ∧ q - p < 587 :=
  ⟨344567, 344587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c588 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 588^2 ∧ 588^2 < q ∧ q - p < 588 :=
  ⟨345739, 345749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c589 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 589^2 ∧ 589^2 < q ∧ q - p < 589 :=
  ⟨346903, 346933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c590 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 590^2 ∧ 590^2 < q ∧ q - p < 590 :=
  ⟨348097, 348149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c591 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 591^2 ∧ 591^2 < q ∧ q - p < 591 :=
  ⟨349241, 349291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c592 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 592^2 ∧ 592^2 < q ∧ q - p < 592 :=
  ⟨350459, 350503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c593 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 593^2 ∧ 593^2 < q ∧ q - p < 593 :=
  ⟨351643, 351653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c594 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 594^2 ∧ 594^2 < q ∧ q - p < 594 :=
  ⟨352831, 352837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c595 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 595^2 ∧ 595^2 < q ∧ q - p < 595 :=
  ⟨354023, 354031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c596 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 596^2 ∧ 596^2 < q ∧ q - p < 596 :=
  ⟨355211, 355261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c597 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 597^2 ∧ 597^2 < q ∧ q - p < 597 :=
  ⟨356399, 356441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c598 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 598^2 ∧ 598^2 < q ∧ q - p < 598 :=
  ⟨357593, 357611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c599 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 599^2 ∧ 599^2 < q ∧ q - p < 599 :=
  ⟨358793, 358811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c600 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 600^2 ∧ 600^2 < q ∧ q - p < 600 :=
  ⟨359987, 360007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c601 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 601^2 ∧ 601^2 < q ∧ q - p < 601 :=
  ⟨361183, 361211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c602 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 602^2 ∧ 602^2 < q ∧ q - p < 602 :=
  ⟨362393, 362407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c603 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 603^2 ∧ 603^2 < q ∧ q - p < 603 :=
  ⟨363589, 363611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c604 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 604^2 ∧ 604^2 < q ∧ q - p < 604 :=
  ⟨364801, 364829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c605 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 605^2 ∧ 605^2 < q ∧ q - p < 605 :=
  ⟨366019, 366029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c606 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 606^2 ∧ 606^2 < q ∧ q - p < 606 :=
  ⟨367231, 367243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c607 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 607^2 ∧ 607^2 < q ∧ q - p < 607 :=
  ⟨368447, 368453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c608 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 608^2 ∧ 608^2 < q ∧ q - p < 608 :=
  ⟨369661, 369673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c609 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 609^2 ∧ 609^2 < q ∧ q - p < 609 :=
  ⟨370879, 370883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c610 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 610^2 ∧ 610^2 < q ∧ q - p < 610 :=
  ⟨372067, 372107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c611 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 611^2 ∧ 611^2 < q ∧ q - p < 611 :=
  ⟨373301, 373327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c612 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 612^2 ∧ 612^2 < q ∧ q - p < 612 :=
  ⟨374537, 374557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c613 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 613^2 ∧ 613^2 < q ∧ q - p < 613 :=
  ⟨375761, 375773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c614 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 614^2 ∧ 614^2 < q ∧ q - p < 614 :=
  ⟨376969, 377011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c615 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 615^2 ∧ 615^2 < q ∧ q - p < 615 :=
  ⟨378223, 378229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c616 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 616^2 ∧ 616^2 < q ∧ q - p < 616 :=
  ⟨379451, 379459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c617 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 617^2 ∧ 617^2 < q ∧ q - p < 617 :=
  ⟨380657, 380707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c618 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 618^2 ∧ 618^2 < q ∧ q - p < 618 :=
  ⟨381917, 381937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c619 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 619^2 ∧ 619^2 < q ∧ q - p < 619 :=
  ⟨383153, 383171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c620 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 620^2 ∧ 620^2 < q ∧ q - p < 620 :=
  ⟨384383, 384403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c621 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 621^2 ∧ 621^2 < q ∧ q - p < 621 :=
  ⟨385639, 385657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c622 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 622^2 ∧ 622^2 < q ∧ q - p < 622 :=
  ⟨386851, 386887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c623 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 623^2 ∧ 623^2 < q ∧ q - p < 623 :=
  ⟨388117, 388133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c624 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 624^2 ∧ 624^2 < q ∧ q - p < 624 :=
  ⟨389369, 389381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c625 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 625^2 ∧ 625^2 < q ∧ q - p < 625 :=
  ⟨390581, 390647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c626 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 626^2 ∧ 626^2 < q ∧ q - p < 626 :=
  ⟨391873, 391879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c627 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 627^2 ∧ 627^2 < q ∧ q - p < 627 :=
  ⟨393121, 393137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c628 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 628^2 ∧ 628^2 < q ∧ q - p < 628 :=
  ⟨394369, 394393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c629 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 629^2 ∧ 629^2 < q ∧ q - p < 629 :=
  ⟨395627, 395657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c630 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 630^2 ∧ 630^2 < q ∧ q - p < 630 :=
  ⟨396887, 396919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c631 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 631^2 ∧ 631^2 < q ∧ q - p < 631 :=
  ⟨398149, 398171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c632 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 632^2 ∧ 632^2 < q ∧ q - p < 632 :=
  ⟨399409, 399433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c633 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 633^2 ∧ 633^2 < q ∧ q - p < 633 :=
  ⟨400681, 400703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c634 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 634^2 ∧ 634^2 < q ∧ q - p < 634 :=
  ⟨401953, 401957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c635 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 635^2 ∧ 635^2 < q ∧ q - p < 635 :=
  ⟨403219, 403241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c636 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 636^2 ∧ 636^2 < q ∧ q - p < 636 :=
  ⟨404489, 404497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c637 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 637^2 ∧ 637^2 < q ∧ q - p < 637 :=
  ⟨405767, 405781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c638 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 638^2 ∧ 638^2 < q ∧ q - p < 638 :=
  ⟨407023, 407047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c639 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 639^2 ∧ 639^2 < q ∧ q - p < 639 :=
  ⟨408311, 408337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c640 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 640^2 ∧ 640^2 < q ∧ q - p < 640 :=
  ⟨409597, 409609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c641 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 641^2 ∧ 641^2 < q ∧ q - p < 641 :=
  ⟨410857, 410899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c642 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 642^2 ∧ 642^2 < q ∧ q - p < 642 :=
  ⟨412157, 412171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c643 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 643^2 ∧ 643^2 < q ∧ q - p < 643 :=
  ⟨413443, 413461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c644 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 644^2 ∧ 644^2 < q ∧ q - p < 644 :=
  ⟨414731, 414737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c645 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 645^2 ∧ 645^2 < q ∧ q - p < 645 :=
  ⟨416023, 416071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c646 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 646^2 ∧ 646^2 < q ∧ q - p < 646 :=
  ⟨417311, 417317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c647 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 647^2 ∧ 647^2 < q ∧ q - p < 647 :=
  ⟨418603, 418631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c648 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 648^2 ∧ 648^2 < q ∧ q - p < 648 :=
  ⟨419893, 419921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c649 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 649^2 ∧ 649^2 < q ∧ q - p < 649 :=
  ⟨421189, 421207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c650 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 650^2 ∧ 650^2 < q ∧ q - p < 650 :=
  ⟨422479, 422537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c651 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 651^2 ∧ 651^2 < q ∧ q - p < 651 :=
  ⟨423791, 423803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c652 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 652^2 ∧ 652^2 < q ∧ q - p < 652 :=
  ⟨425101, 425107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c653 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 653^2 ∧ 653^2 < q ∧ q - p < 653 :=
  ⟨426407, 426421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c654 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 654^2 ∧ 654^2 < q ∧ q - p < 654 :=
  ⟨427711, 427717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c655 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 655^2 ∧ 655^2 < q ∧ q - p < 655 :=
  ⟨429017, 429043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c656 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 656^2 ∧ 656^2 < q ∧ q - p < 656 :=
  ⟨430333, 430343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c657 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 657^2 ∧ 657^2 < q ∧ q - p < 657 :=
  ⟨431621, 431657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c658 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 658^2 ∧ 658^2 < q ∧ q - p < 658 :=
  ⟨432961, 432979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c659 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 659^2 ∧ 659^2 < q ∧ q - p < 659 :=
  ⟨434267, 434293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c660 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 660^2 ∧ 660^2 < q ∧ q - p < 660 :=
  ⟨435593, 435619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c661 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 661^2 ∧ 661^2 < q ∧ q - p < 661 :=
  ⟨436913, 436957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c662 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 662^2 ∧ 662^2 < q ∧ q - p < 662 :=
  ⟨438241, 438253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c663 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 663^2 ∧ 663^2 < q ∧ q - p < 663 :=
  ⟨439567, 439573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c664 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 664^2 ∧ 664^2 < q ∧ q - p < 664 :=
  ⟨440893, 440903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c665 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 665^2 ∧ 665^2 < q ∧ q - p < 665 :=
  ⟨442217, 442229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c666 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 666^2 ∧ 666^2 < q ∧ q - p < 666 :=
  ⟨443551, 443561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c667 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 667^2 ∧ 667^2 < q ∧ q - p < 667 :=
  ⟨444887, 444893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c668 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 668^2 ∧ 668^2 < q ∧ q - p < 668 :=
  ⟨446221, 446227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c669 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 669^2 ∧ 669^2 < q ∧ q - p < 669 :=
  ⟨447541, 447569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c670 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 670^2 ∧ 670^2 < q ∧ q - p < 670 :=
  ⟨448883, 448907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c671 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 671^2 ∧ 671^2 < q ∧ q - p < 671 :=
  ⟨450239, 450257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c672 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 672^2 ∧ 672^2 < q ∧ q - p < 672 :=
  ⟨451579, 451601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c673 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 673^2 ∧ 673^2 < q ∧ q - p < 673 :=
  ⟨452923, 452953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c674 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 674^2 ∧ 674^2 < q ∧ q - p < 674 :=
  ⟨454253, 454277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c675 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 675^2 ∧ 675^2 < q ∧ q - p < 675 :=
  ⟨455603, 455627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c676 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 676^2 ∧ 676^2 < q ∧ q - p < 676 :=
  ⟨456959, 456979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c677 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 677^2 ∧ 677^2 < q ∧ q - p < 677 :=
  ⟨458327, 458333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c678 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 678^2 ∧ 678^2 < q ∧ q - p < 678 :=
  ⟨459677, 459691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c679 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 679^2 ∧ 679^2 < q ∧ q - p < 679 :=
  ⟨461017, 461051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c680 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 680^2 ∧ 680^2 < q ∧ q - p < 680 :=
  ⟨462377, 462401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c681 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 681^2 ∧ 681^2 < q ∧ q - p < 681 :=
  ⟨463753, 463763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c682 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 682^2 ∧ 682^2 < q ∧ q - p < 682 :=
  ⟨465119, 465133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c683 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 683^2 ∧ 683^2 < q ∧ q - p < 683 :=
  ⟨466483, 466517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c684 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 684^2 ∧ 684^2 < q ∧ q - p < 684 :=
  ⟨467833, 467867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c685 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 685^2 ∧ 685^2 < q ∧ q - p < 685 :=
  ⟨469219, 469229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c686 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 686^2 ∧ 686^2 < q ∧ q - p < 686 :=
  ⟨470593, 470597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c687 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 687^2 ∧ 687^2 < q ∧ q - p < 687 :=
  ⟨471959, 471997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c688 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 688^2 ∧ 688^2 < q ∧ q - p < 688 :=
  ⟨473327, 473351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c689 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 689^2 ∧ 689^2 < q ∧ q - p < 689 :=
  ⟨474709, 474737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c690 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 690^2 ∧ 690^2 < q ∧ q - p < 690 :=
  ⟨476089, 476101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c691 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 691^2 ∧ 691^2 < q ∧ q - p < 691 :=
  ⟨477469, 477497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c692 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 692^2 ∧ 692^2 < q ∧ q - p < 692 :=
  ⟨478861, 478871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c693 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 693^2 ∧ 693^2 < q ∧ q - p < 693 :=
  ⟨480209, 480287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c694 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 694^2 ∧ 694^2 < q ∧ q - p < 694 :=
  ⟨481633, 481639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c695 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 695^2 ∧ 695^2 < q ∧ q - p < 695 :=
  ⟨483017, 483031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c696 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 696^2 ∧ 696^2 < q ∧ q - p < 696 :=
  ⟨484411, 484417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c697 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 697^2 ∧ 697^2 < q ∧ q - p < 697 :=
  ⟨485777, 485819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c698 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 698^2 ∧ 698^2 < q ∧ q - p < 698 :=
  ⟨487187, 487211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c699 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 699^2 ∧ 699^2 < q ∧ q - p < 699 :=
  ⟨488573, 488603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c700 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 700^2 ∧ 700^2 < q ∧ q - p < 700 :=
  ⟨489989, 490001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c701 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 701^2 ∧ 701^2 < q ∧ q - p < 701 :=
  ⟨491377, 491417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c702 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 702^2 ∧ 702^2 < q ∧ q - p < 702 :=
  ⟨492799, 492839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c703 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 703^2 ∧ 703^2 < q ∧ q - p < 703 :=
  ⟨494191, 494213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c704 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 704^2 ∧ 704^2 < q ∧ q - p < 704 :=
  ⟨495613, 495617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c705 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 705^2 ∧ 705^2 < q ∧ q - p < 705 :=
  ⟨497017, 497041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c706 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 706^2 ∧ 706^2 < q ∧ q - p < 706 :=
  ⟨498409, 498439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c707 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 707^2 ∧ 707^2 < q ∧ q - p < 707 :=
  ⟨499819, 499853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c708 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 708^2 ∧ 708^2 < q ∧ q - p < 708 :=
  ⟨501257, 501271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c709 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 709^2 ∧ 709^2 < q ∧ q - p < 709 :=
  ⟨502669, 502687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c710 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 710^2 ∧ 710^2 < q ∧ q - p < 710 :=
  ⟨504073, 504103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c711 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 711^2 ∧ 711^2 < q ∧ q - p < 711 :=
  ⟨505513, 505523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c712 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 712^2 ∧ 712^2 < q ∧ q - p < 712 :=
  ⟨506941, 506963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c713 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 713^2 ∧ 713^2 < q ∧ q - p < 713 :=
  ⟨508367, 508373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c714 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 714^2 ∧ 714^2 < q ∧ q - p < 714 :=
  ⟨509783, 509797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c715 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 715^2 ∧ 715^2 < q ∧ q - p < 715 :=
  ⟨511223, 511237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c716 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 716^2 ∧ 716^2 < q ∧ q - p < 716 :=
  ⟨512641, 512657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c717 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 717^2 ∧ 717^2 < q ∧ q - p < 717 :=
  ⟨514081, 514093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c718 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 718^2 ∧ 718^2 < q ∧ q - p < 718 :=
  ⟨515519, 515539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c719 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 719^2 ∧ 719^2 < q ∧ q - p < 719 :=
  ⟨516959, 516973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c720 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 720^2 ∧ 720^2 < q ∧ q - p < 720 :=
  ⟨518389, 518411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c721 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 721^2 ∧ 721^2 < q ∧ q - p < 721 :=
  ⟨519817, 519863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c722 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 722^2 ∧ 722^2 < q ∧ q - p < 722 :=
  ⟨521281, 521299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c723 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 723^2 ∧ 723^2 < q ∧ q - p < 723 :=
  ⟨522719, 522737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c724 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 724^2 ∧ 724^2 < q ∧ q - p < 724 :=
  ⟨524171, 524189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c725 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 725^2 ∧ 725^2 < q ∧ q - p < 725 :=
  ⟨525607, 525641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c726 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 726^2 ∧ 726^2 < q ∧ q - p < 726 :=
  ⟨527071, 527081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c727 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 727^2 ∧ 727^2 < q ∧ q - p < 727 :=
  ⟨528527, 528559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c728 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 728^2 ∧ 728^2 < q ∧ q - p < 728 :=
  ⟨529981, 529987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c729 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 729^2 ∧ 729^2 < q ∧ q - p < 729 :=
  ⟨531383, 531457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c730 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 730^2 ∧ 730^2 < q ∧ q - p < 730 :=
  ⟨532867, 532907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c731 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 731^2 ∧ 731^2 < q ∧ q - p < 731 :=
  ⟨534341, 534367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c732 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 732^2 ∧ 732^2 < q ∧ q - p < 732 :=
  ⟨535811, 535849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c733 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 733^2 ∧ 733^2 < q ∧ q - p < 733 :=
  ⟨537287, 537307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c734 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 734^2 ∧ 734^2 < q ∧ q - p < 734 :=
  ⟨538751, 538763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c735 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 735^2 ∧ 735^2 < q ∧ q - p < 735 :=
  ⟨540217, 540233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c736 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 736^2 ∧ 736^2 < q ∧ q - p < 736 :=
  ⟨541693, 541699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c737 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 737^2 ∧ 737^2 < q ∧ q - p < 737 :=
  ⟨543163, 543187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c738 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 738^2 ∧ 738^2 < q ∧ q - p < 738 :=
  ⟨544631, 544651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c739 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 739^2 ∧ 739^2 < q ∧ q - p < 739 :=
  ⟨546109, 546137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c740 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 740^2 ∧ 740^2 < q ∧ q - p < 740 :=
  ⟨547583, 547601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c741 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 741^2 ∧ 741^2 < q ∧ q - p < 741 :=
  ⟨549071, 549089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c742 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 742^2 ∧ 742^2 < q ∧ q - p < 742 :=
  ⟨550553, 550577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c743 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 743^2 ∧ 743^2 < q ∧ q - p < 743 :=
  ⟨552047, 552053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c744 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 744^2 ∧ 744^2 < q ∧ q - p < 744 :=
  ⟨553529, 553543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c745 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 745^2 ∧ 745^2 < q ∧ q - p < 745 :=
  ⟨554977, 555029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c746 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 746^2 ∧ 746^2 < q ∧ q - p < 746 :=
  ⟨556513, 556519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c747 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 747^2 ∧ 747^2 < q ∧ q - p < 747 :=
  ⟨558007, 558017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c748 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 748^2 ∧ 748^2 < q ∧ q - p < 748 :=
  ⟨559483, 559511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c749 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 749^2 ∧ 749^2 < q ∧ q - p < 749 :=
  ⟨560977, 561019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c750 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 750^2 ∧ 750^2 < q ∧ q - p < 750 :=
  ⟨562493, 562501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c751 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 751^2 ∧ 751^2 < q ∧ q - p < 751 :=
  ⟨563999, 564013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c752 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 752^2 ∧ 752^2 < q ∧ q - p < 752 :=
  ⟨565489, 565507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c753 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 753^2 ∧ 753^2 < q ∧ q - p < 753 :=
  ⟨566999, 567011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c754 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 754^2 ∧ 754^2 < q ∧ q - p < 754 :=
  ⟨568493, 568523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c755 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 755^2 ∧ 755^2 < q ∧ q - p < 755 :=
  ⟨570013, 570029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c756 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 756^2 ∧ 756^2 < q ∧ q - p < 756 :=
  ⟨571531, 571541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c757 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 757^2 ∧ 757^2 < q ∧ q - p < 757 :=
  ⟨573047, 573101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c758 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 758^2 ∧ 758^2 < q ∧ q - p < 758 :=
  ⟨574547, 574597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c759 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 759^2 ∧ 759^2 < q ∧ q - p < 759 :=
  ⟨576049, 576089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c760 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 760^2 ∧ 760^2 < q ∧ q - p < 760 :=
  ⟨577589, 577601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c761 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 761^2 ∧ 761^2 < q ∧ q - p < 761 :=
  ⟨579119, 579133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c762 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 762^2 ∧ 762^2 < q ∧ q - p < 762 :=
  ⟨580639, 580663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c763 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 763^2 ∧ 763^2 < q ∧ q - p < 763 :=
  ⟨582167, 582173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c764 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 764^2 ∧ 764^2 < q ∧ q - p < 764 :=
  ⟨583673, 583697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c765 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 765^2 ∧ 765^2 < q ∧ q - p < 765 :=
  ⟨585217, 585251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c766 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 766^2 ∧ 766^2 < q ∧ q - p < 766 :=
  ⟨586741, 586769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c767 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 767^2 ∧ 767^2 < q ∧ q - p < 767 :=
  ⟨588277, 588293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c768 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 768^2 ∧ 768^2 < q ∧ q - p < 768 :=
  ⟨589811, 589829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c769 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 769^2 ∧ 769^2 < q ∧ q - p < 769 :=
  ⟨591341, 591377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c770 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 770^2 ∧ 770^2 < q ∧ q - p < 770 :=
  ⟨592897, 592903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c771 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 771^2 ∧ 771^2 < q ∧ q - p < 771 :=
  ⟨594427, 594449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c772 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 772^2 ∧ 772^2 < q ∧ q - p < 772 :=
  ⟨595981, 596009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c773 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 773^2 ∧ 773^2 < q ∧ q - p < 773 :=
  ⟨597523, 597539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c774 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 774^2 ∧ 774^2 < q ∧ q - p < 774 :=
  ⟨599069, 599087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c775 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 775^2 ∧ 775^2 < q ∧ q - p < 775 :=
  ⟨600623, 600631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c776 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 776^2 ∧ 776^2 < q ∧ q - p < 776 :=
  ⟨602153, 602179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c777 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 777^2 ∧ 777^2 < q ∧ q - p < 777 :=
  ⟨603719, 603731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c778 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 778^2 ∧ 778^2 < q ∧ q - p < 778 :=
  ⟨605261, 605309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c779 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 779^2 ∧ 779^2 < q ∧ q - p < 779 :=
  ⟨606839, 606847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c780 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 780^2 ∧ 780^2 < q ∧ q - p < 780 :=
  ⟨608393, 608401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c781 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 781^2 ∧ 781^2 < q ∧ q - p < 781 :=
  ⟨609929, 609979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c782 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 782^2 ∧ 782^2 < q ∧ q - p < 782 :=
  ⟨611497, 611531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c783 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 783^2 ∧ 783^2 < q ∧ q - p < 783 :=
  ⟨613061, 613097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c784 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 784^2 ∧ 784^2 < q ∧ q - p < 784 :=
  ⟨614639, 614657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c785 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 785^2 ∧ 785^2 < q ∧ q - p < 785 :=
  ⟨616223, 616229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c786 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 786^2 ∧ 786^2 < q ∧ q - p < 786 :=
  ⟨617791, 617801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c787 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 787^2 ∧ 787^2 < q ∧ q - p < 787 :=
  ⟨619363, 619373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c788 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 788^2 ∧ 788^2 < q ∧ q - p < 788 :=
  ⟨620933, 620947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c789 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 789^2 ∧ 789^2 < q ∧ q - p < 789 :=
  ⟨622519, 622529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c790 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 790^2 ∧ 790^2 < q ∧ q - p < 790 :=
  ⟨624097, 624119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c791 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 791^2 ∧ 791^2 < q ∧ q - p < 791 :=
  ⟨625663, 625697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c792 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 792^2 ∧ 792^2 < q ∧ q - p < 792 :=
  ⟨627257, 627269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c793 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 793^2 ∧ 793^2 < q ∧ q - p < 793 :=
  ⟨628841, 628861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c794 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 794^2 ∧ 794^2 < q ∧ q - p < 794 :=
  ⟨630433, 630451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c795 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 795^2 ∧ 795^2 < q ∧ q - p < 795 :=
  ⟨631993, 632029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c796 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 796^2 ∧ 796^2 < q ∧ q - p < 796 :=
  ⟨633613, 633623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c797 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 797^2 ∧ 797^2 < q ∧ q - p < 797 :=
  ⟨635207, 635249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c798 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 798^2 ∧ 798^2 < q ∧ q - p < 798 :=
  ⟨636781, 636809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c799 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 799^2 ∧ 799^2 < q ∧ q - p < 799 :=
  ⟨638371, 638423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c800 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 800^2 ∧ 800^2 < q ∧ q - p < 800 :=
  ⟨639997, 640007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c801 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 801^2 ∧ 801^2 < q ∧ q - p < 801 :=
  ⟨641581, 641623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c802 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 802^2 ∧ 802^2 < q ∧ q - p < 802 :=
  ⟨643199, 643213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c803 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 803^2 ∧ 803^2 < q ∧ q - p < 803 :=
  ⟨644801, 644837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c804 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 804^2 ∧ 804^2 < q ∧ q - p < 804 :=
  ⟨646411, 646421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c805 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 805^2 ∧ 805^2 < q ∧ q - p < 805 :=
  ⟨648019, 648029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c806 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 806^2 ∧ 806^2 < q ∧ q - p < 806 :=
  ⟨649633, 649639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c807 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 807^2 ∧ 807^2 < q ∧ q - p < 807 :=
  ⟨651247, 651251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c808 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 808^2 ∧ 808^2 < q ∧ q - p < 808 :=
  ⟨652853, 652871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c809 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 809^2 ∧ 809^2 < q ∧ q - p < 809 :=
  ⟨654439, 654491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c810 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 810^2 ∧ 810^2 < q ∧ q - p < 810 :=
  ⟨656077, 656113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c811 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 811^2 ∧ 811^2 < q ∧ q - p < 811 :=
  ⟨657719, 657743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c812 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 812^2 ∧ 812^2 < q ∧ q - p < 812 :=
  ⟨659333, 659353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c813 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 813^2 ∧ 813^2 < q ∧ q - p < 813 :=
  ⟨660949, 660973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c814 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 814^2 ∧ 814^2 < q ∧ q - p < 814 :=
  ⟨662591, 662617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c815 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 815^2 ∧ 815^2 < q ∧ q - p < 815 :=
  ⟨664211, 664243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c816 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 816^2 ∧ 816^2 < q ∧ q - p < 816 :=
  ⟨665843, 665857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c817 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 817^2 ∧ 817^2 < q ∧ q - p < 817 :=
  ⟨667487, 667501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c818 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 818^2 ∧ 818^2 < q ∧ q - p < 818 :=
  ⟨669121, 669127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c819 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 819^2 ∧ 819^2 < q ∧ q - p < 819 :=
  ⟨670739, 670763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c820 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 820^2 ∧ 820^2 < q ∧ q - p < 820 :=
  ⟨672379, 672439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c821 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 821^2 ∧ 821^2 < q ∧ q - p < 821 :=
  ⟨674017, 674057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c822 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 822^2 ∧ 822^2 < q ∧ q - p < 822 :=
  ⟨675643, 675713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c823 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 823^2 ∧ 823^2 < q ∧ q - p < 823 :=
  ⟨677323, 677333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c824 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 824^2 ∧ 824^2 < q ∧ q - p < 824 :=
  ⟨678971, 678989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c825 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 825^2 ∧ 825^2 < q ∧ q - p < 825 :=
  ⟨680623, 680633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c826 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 826^2 ∧ 826^2 < q ∧ q - p < 826 :=
  ⟨682259, 682277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c827 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 827^2 ∧ 827^2 < q ∧ q - p < 827 :=
  ⟨683923, 683933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c828 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 828^2 ∧ 828^2 < q ∧ q - p < 828 :=
  ⟨685547, 685591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c829 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 829^2 ∧ 829^2 < q ∧ q - p < 829 :=
  ⟨687233, 687277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c830 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 830^2 ∧ 830^2 < q ∧ q - p < 830 :=
  ⟨688889, 688907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c831 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 831^2 ∧ 831^2 < q ∧ q - p < 831 :=
  ⟨690553, 690583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c832 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 832^2 ∧ 832^2 < q ∧ q - p < 832 :=
  ⟨692221, 692239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c833 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 833^2 ∧ 833^2 < q ∧ q - p < 833 :=
  ⟨693881, 693943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c834 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 834^2 ∧ 834^2 < q ∧ q - p < 834 :=
  ⟨695509, 695561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c835 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 835^2 ∧ 835^2 < q ∧ q - p < 835 :=
  ⟨697217, 697259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c836 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 836^2 ∧ 836^2 < q ∧ q - p < 836 :=
  ⟨698891, 698899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c837 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 837^2 ∧ 837^2 < q ∧ q - p < 837 :=
  ⟨700561, 700571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c838 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 838^2 ∧ 838^2 < q ∧ q - p < 838 :=
  ⟨702239, 702257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c839 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 839^2 ∧ 839^2 < q ∧ q - p < 839 :=
  ⟨703907, 703943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c840 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 840^2 ∧ 840^2 < q ∧ q - p < 840 :=
  ⟨705559, 705613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c841 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 841^2 ∧ 841^2 < q ∧ q - p < 841 :=
  ⟨707279, 707293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c842 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 842^2 ∧ 842^2 < q ∧ q - p < 842 :=
  ⟨708959, 708979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c843 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 843^2 ∧ 843^2 < q ∧ q - p < 843 :=
  ⟨710641, 710663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c844 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 844^2 ∧ 844^2 < q ∧ q - p < 844 :=
  ⟨712331, 712339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c845 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 845^2 ∧ 845^2 < q ∧ q - p < 845 :=
  ⟨713987, 714029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c846 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 846^2 ∧ 846^2 < q ∧ q - p < 846 :=
  ⟨715699, 715727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c847 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 847^2 ∧ 847^2 < q ∧ q - p < 847 :=
  ⟨717397, 717413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c848 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 848^2 ∧ 848^2 < q ∧ q - p < 848 :=
  ⟨719101, 719119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c849 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 849^2 ∧ 849^2 < q ∧ q - p < 849 :=
  ⟨720793, 720829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c850 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 850^2 ∧ 850^2 < q ∧ q - p < 850 :=
  ⟨722489, 722509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c851 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 851^2 ∧ 851^2 < q ∧ q - p < 851 :=
  ⟨724187, 724211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c852 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 852^2 ∧ 852^2 < q ∧ q - p < 852 :=
  ⟨725897, 725909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c853 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 853^2 ∧ 853^2 < q ∧ q - p < 853 :=
  ⟨727589, 727613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c854 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 854^2 ∧ 854^2 < q ∧ q - p < 854 :=
  ⟨729301, 729329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c855 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 855^2 ∧ 855^2 < q ∧ q - p < 855 :=
  ⟨730999, 731033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c856 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 856^2 ∧ 856^2 < q ∧ q - p < 856 :=
  ⟨732731, 732749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c857 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 857^2 ∧ 857^2 < q ∧ q - p < 857 :=
  ⟨734443, 734471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c858 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 858^2 ∧ 858^2 < q ∧ q - p < 858 :=
  ⟨736159, 736181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c859 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 859^2 ∧ 859^2 < q ∧ q - p < 859 :=
  ⟨737873, 737887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c860 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 860^2 ∧ 860^2 < q ∧ q - p < 860 :=
  ⟨739579, 739601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c861 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 861^2 ∧ 861^2 < q ∧ q - p < 861 :=
  ⟨741283, 741337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c862 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 862^2 ∧ 862^2 < q ∧ q - p < 862 :=
  ⟨743027, 743047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c863 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 863^2 ∧ 863^2 < q ∧ q - p < 863 :=
  ⟨744767, 744791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c864 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 864^2 ∧ 864^2 < q ∧ q - p < 864 :=
  ⟨746483, 746497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c865 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 865^2 ∧ 865^2 < q ∧ q - p < 865 :=
  ⟨748219, 748249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c866 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 866^2 ∧ 866^2 < q ∧ q - p < 866 :=
  ⟨749941, 749971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c867 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 867^2 ∧ 867^2 < q ∧ q - p < 867 :=
  ⟨751669, 751691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c868 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 868^2 ∧ 868^2 < q ∧ q - p < 868 :=
  ⟨753421, 753427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c869 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 869^2 ∧ 869^2 < q ∧ q - p < 869 :=
  ⟨755147, 755171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c870 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 870^2 ∧ 870^2 < q ∧ q - p < 870 :=
  ⟨756887, 756919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c871 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 871^2 ∧ 871^2 < q ∧ q - p < 871 :=
  ⟨758633, 758671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c872 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 872^2 ∧ 872^2 < q ∧ q - p < 872 :=
  ⟨760373, 760411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c873 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 873^2 ∧ 873^2 < q ∧ q - p < 873 :=
  ⟨762121, 762187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c874 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 874^2 ∧ 874^2 < q ∧ q - p < 874 :=
  ⟨763859, 763879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c875 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 875^2 ∧ 875^2 < q ∧ q - p < 875 :=
  ⟨765623, 765649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c876 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 876^2 ∧ 876^2 < q ∧ q - p < 876 :=
  ⟨767359, 767381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c877 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 877^2 ∧ 877^2 < q ∧ q - p < 877 :=
  ⟨769123, 769147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c878 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 878^2 ∧ 878^2 < q ∧ q - p < 878 :=
  ⟨770881, 770897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c879 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 879^2 ∧ 879^2 < q ∧ q - p < 879 :=
  ⟨772631, 772649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c880 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 880^2 ∧ 880^2 < q ∧ q - p < 880 :=
  ⟨774377, 774427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c881 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 881^2 ∧ 881^2 < q ∧ q - p < 881 :=
  ⟨776159, 776173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c882 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 882^2 ∧ 882^2 < q ∧ q - p < 882 :=
  ⟨777919, 777977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c883 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 883^2 ∧ 883^2 < q ∧ q - p < 883 :=
  ⟨779663, 779693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c884 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 884^2 ∧ 884^2 < q ∧ q - p < 884 :=
  ⟨781453, 781481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c885 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 885^2 ∧ 885^2 < q ∧ q - p < 885 :=
  ⟨783197, 783227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c886 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 886^2 ∧ 886^2 < q ∧ q - p < 886 :=
  ⟨784981, 785003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c887 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 887^2 ∧ 887^2 < q ∧ q - p < 887 :=
  ⟨786763, 786803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c888 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 888^2 ∧ 888^2 < q ∧ q - p < 888 :=
  ⟨788537, 788549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c889 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 889^2 ∧ 889^2 < q ∧ q - p < 889 :=
  ⟨790291, 790327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c890 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 890^2 ∧ 890^2 < q ∧ q - p < 890 :=
  ⟨792073, 792101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c891 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 891^2 ∧ 891^2 < q ∧ q - p < 891 :=
  ⟨793867, 793889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c892 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 892^2 ∧ 892^2 < q ∧ q - p < 892 :=
  ⟨795661, 795667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c893 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 893^2 ∧ 893^2 < q ∧ q - p < 893 :=
  ⟨797429, 797473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c894 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 894^2 ∧ 894^2 < q ∧ q - p < 894 :=
  ⟨799223, 799259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c895 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 895^2 ∧ 895^2 < q ∧ q - p < 895 :=
  ⟨801019, 801037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c896 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 896^2 ∧ 896^2 < q ∧ q - p < 896 :=
  ⟨802811, 802829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c897 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 897^2 ∧ 897^2 < q ∧ q - p < 897 :=
  ⟨804607, 804611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c898 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 898^2 ∧ 898^2 < q ∧ q - p < 898 :=
  ⟨806389, 806447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c899 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 899^2 ∧ 899^2 < q ∧ q - p < 899 :=
  ⟨808187, 808211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c900 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 900^2 ∧ 900^2 < q ∧ q - p < 900 :=
  ⟨809993, 810013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c901 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 901^2 ∧ 901^2 < q ∧ q - p < 901 :=
  ⟨811799, 811819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c902 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 902^2 ∧ 902^2 < q ∧ q - p < 902 :=
  ⟨813601, 813613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c903 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 903^2 ∧ 903^2 < q ∧ q - p < 903 :=
  ⟨815401, 815411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c904 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 904^2 ∧ 904^2 < q ∧ q - p < 904 :=
  ⟨817211, 817237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c905 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 905^2 ∧ 905^2 < q ∧ q - p < 905 :=
  ⟨819017, 819029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c906 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 906^2 ∧ 906^2 < q ∧ q - p < 906 :=
  ⟨820793, 820837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c907 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 907^2 ∧ 907^2 < q ∧ q - p < 907 :=
  ⟨822631, 822667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c908 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 908^2 ∧ 908^2 < q ∧ q - p < 908 :=
  ⟨824459, 824477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c909 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 909^2 ∧ 909^2 < q ∧ q - p < 909 :=
  ⟨826271, 826283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c910 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 910^2 ∧ 910^2 < q ∧ q - p < 910 :=
  ⟨828071, 828101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c911 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 911^2 ∧ 911^2 < q ∧ q - p < 911 :=
  ⟨829883, 829949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c912 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 912^2 ∧ 912^2 < q ∧ q - p < 912 :=
  ⟨831739, 831751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c913 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 913^2 ∧ 913^2 < q ∧ q - p < 913 :=
  ⟨833563, 833593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c914 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 914^2 ∧ 914^2 < q ∧ q - p < 914 :=
  ⟨835391, 835399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c915 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 915^2 ∧ 915^2 < q ∧ q - p < 915 :=
  ⟨837203, 837257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c916 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 916^2 ∧ 916^2 < q ∧ q - p < 916 :=
  ⟨839051, 839071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c917 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 917^2 ∧ 917^2 < q ∧ q - p < 917 :=
  ⟨840863, 840907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c918 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 918^2 ∧ 918^2 < q ∧ q - p < 918 :=
  ⟨842701, 842729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c919 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 919^2 ∧ 919^2 < q ∧ q - p < 919 :=
  ⟨844553, 844601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c920 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 920^2 ∧ 920^2 < q ∧ q - p < 920 :=
  ⟨846397, 846401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c921 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 921^2 ∧ 921^2 < q ∧ q - p < 921 :=
  ⟨848227, 848251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c922 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 922^2 ∧ 922^2 < q ∧ q - p < 922 :=
  ⟨850081, 850093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c923 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 923^2 ∧ 923^2 < q ∧ q - p < 923 :=
  ⟨851899, 851953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c924 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 924^2 ∧ 924^2 < q ∧ q - p < 924 :=
  ⟨853763, 853793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c925 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 925^2 ∧ 925^2 < q ∧ q - p < 925 :=
  ⟨855619, 855641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c926 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 926^2 ∧ 926^2 < q ∧ q - p < 926 :=
  ⟨857471, 857513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c927 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 927^2 ∧ 927^2 < q ∧ q - p < 927 :=
  ⟨859321, 859361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c928 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 928^2 ∧ 928^2 < q ∧ q - p < 928 :=
  ⟨861167, 861191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c929 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 929^2 ∧ 929^2 < q ∧ q - p < 929 :=
  ⟨863017, 863047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c930 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 930^2 ∧ 930^2 < q ∧ q - p < 930 :=
  ⟨864887, 864901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c931 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 931^2 ∧ 931^2 < q ∧ q - p < 931 :=
  ⟨866759, 866777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c932 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 932^2 ∧ 932^2 < q ∧ q - p < 932 :=
  ⟨868613, 868639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c933 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 933^2 ∧ 933^2 < q ∧ q - p < 933 :=
  ⟨870479, 870491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c934 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 934^2 ∧ 934^2 < q ∧ q - p < 934 :=
  ⟨872353, 872369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c935 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 935^2 ∧ 935^2 < q ∧ q - p < 935 :=
  ⟨874217, 874229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c936 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 936^2 ∧ 936^2 < q ∧ q - p < 936 :=
  ⟨876079, 876097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c937 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 937^2 ∧ 937^2 < q ∧ q - p < 937 :=
  ⟨877949, 877997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c938 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 938^2 ∧ 938^2 < q ∧ q - p < 938 :=
  ⟨879839, 879859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c939 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 939^2 ∧ 939^2 < q ∧ q - p < 939 :=
  ⟨881711, 881729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c940 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 940^2 ∧ 940^2 < q ∧ q - p < 940 :=
  ⟨883579, 883613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c941 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 941^2 ∧ 941^2 < q ∧ q - p < 941 :=
  ⟨885473, 885487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c942 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 942^2 ∧ 942^2 < q ∧ q - p < 942 :=
  ⟨887333, 887377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c943 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 943^2 ∧ 943^2 < q ∧ q - p < 943 :=
  ⟨889247, 889261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c944 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 944^2 ∧ 944^2 < q ∧ q - p < 944 :=
  ⟨891133, 891151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c945 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 945^2 ∧ 945^2 < q ∧ q - p < 945 :=
  ⟨893023, 893029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c946 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 946^2 ∧ 946^2 < q ∧ q - p < 946 :=
  ⟨894893, 894917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c947 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 947^2 ∧ 947^2 < q ∧ q - p < 947 :=
  ⟨896803, 896837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c948 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 948^2 ∧ 948^2 < q ∧ q - p < 948 :=
  ⟨898691, 898717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c949 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 949^2 ∧ 949^2 < q ∧ q - p < 949 :=
  ⟨900593, 900607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c950 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 950^2 ∧ 950^2 < q ∧ q - p < 950 :=
  ⟨902483, 902501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c951 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 951^2 ∧ 951^2 < q ∧ q - p < 951 :=
  ⟨904399, 904441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c952 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 952^2 ∧ 952^2 < q ∧ q - p < 952 :=
  ⟨906293, 906313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c953 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 953^2 ∧ 953^2 < q ∧ q - p < 953 :=
  ⟨908197, 908213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c954 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 954^2 ∧ 954^2 < q ∧ q - p < 954 :=
  ⟨910109, 910121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c955 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 955^2 ∧ 955^2 < q ∧ q - p < 955 :=
  ⟨912007, 912031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c956 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 956^2 ∧ 956^2 < q ∧ q - p < 956 :=
  ⟨913933, 913943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c957 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 957^2 ∧ 957^2 < q ∧ q - p < 957 :=
  ⟨915839, 915851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c958 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 958^2 ∧ 958^2 < q ∧ q - p < 958 :=
  ⟨917759, 917767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c959 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 959^2 ∧ 959^2 < q ∧ q - p < 959 :=
  ⟨919679, 919691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c960 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 960^2 ∧ 960^2 < q ∧ q - p < 960 :=
  ⟨921589, 921601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c961 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 961^2 ∧ 961^2 < q ∧ q - p < 961 :=
  ⟨923513, 923539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c962 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 962^2 ∧ 962^2 < q ∧ q - p < 962 :=
  ⟨925423, 925447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c963 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 963^2 ∧ 963^2 < q ∧ q - p < 963 :=
  ⟨927361, 927373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c964 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 964^2 ∧ 964^2 < q ∧ q - p < 964 :=
  ⟨929293, 929303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c965 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 965^2 ∧ 965^2 < q ∧ q - p < 965 :=
  ⟨931213, 931237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c966 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 966^2 ∧ 966^2 < q ∧ q - p < 966 :=
  ⟨933151, 933157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c967 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 967^2 ∧ 967^2 < q ∧ q - p < 967 :=
  ⟨935071, 935093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c968 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 968^2 ∧ 968^2 < q ∧ q - p < 968 :=
  ⟨937009, 937031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c969 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 969^2 ∧ 969^2 < q ∧ q - p < 969 :=
  ⟨938953, 938963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c970 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 970^2 ∧ 970^2 < q ∧ q - p < 970 :=
  ⟨940889, 940903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c971 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 971^2 ∧ 971^2 < q ∧ q - p < 971 :=
  ⟨942827, 942847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c972 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 972^2 ∧ 972^2 < q ∧ q - p < 972 :=
  ⟨944777, 944803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c973 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 973^2 ∧ 973^2 < q ∧ q - p < 973 :=
  ⟨946727, 946733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c974 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 974^2 ∧ 974^2 < q ∧ q - p < 974 :=
  ⟨948671, 948707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c975 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 975^2 ∧ 975^2 < q ∧ q - p < 975 :=
  ⟨950617, 950633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c976 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 976^2 ∧ 976^2 < q ∧ q - p < 976 :=
  ⟨952573, 952583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c977 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 977^2 ∧ 977^2 < q ∧ q - p < 977 :=
  ⟨954517, 954539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c978 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 978^2 ∧ 978^2 < q ∧ q - p < 978 :=
  ⟨956477, 956503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c979 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 979^2 ∧ 979^2 < q ∧ q - p < 979 :=
  ⟨958439, 958459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c980 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 980^2 ∧ 980^2 < q ∧ q - p < 980 :=
  ⟨960389, 960419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c981 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 981^2 ∧ 981^2 < q ∧ q - p < 981 :=
  ⟨962341, 962363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c982 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 982^2 ∧ 982^2 < q ∧ q - p < 982 :=
  ⟨964309, 964333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c983 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 983^2 ∧ 983^2 < q ∧ q - p < 983 :=
  ⟨966271, 966293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c984 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 984^2 ∧ 984^2 < q ∧ q - p < 984 :=
  ⟨968251, 968263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c985 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 985^2 ∧ 985^2 < q ∧ q - p < 985 :=
  ⟨970219, 970231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c986 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 986^2 ∧ 986^2 < q ∧ q - p < 986 :=
  ⟨972163, 972197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c987 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 987^2 ∧ 987^2 < q ∧ q - p < 987 :=
  ⟨974167, 974177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c988 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 988^2 ∧ 988^2 < q ∧ q - p < 988 :=
  ⟨976127, 976147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c989 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 989^2 ∧ 989^2 < q ∧ q - p < 989 :=
  ⟨978113, 978149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c990 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 990^2 ∧ 990^2 < q ∧ q - p < 990 :=
  ⟨980081, 980107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c991 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 991^2 ∧ 991^2 < q ∧ q - p < 991 :=
  ⟨982067, 982087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c992 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 992^2 ∧ 992^2 < q ∧ q - p < 992 :=
  ⟨984059, 984083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c993 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 993^2 ∧ 993^2 < q ∧ q - p < 993 :=
  ⟨986047, 986053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c994 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 994^2 ∧ 994^2 < q ∧ q - p < 994 :=
  ⟨988033, 988051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c995 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 995^2 ∧ 995^2 < q ∧ q - p < 995 :=
  ⟨990023, 990037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c996 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 996^2 ∧ 996^2 < q ∧ q - p < 996 :=
  ⟨992011, 992021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c997 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 997^2 ∧ 997^2 < q ∧ q - p < 997 :=
  ⟨993997, 994013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c998 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 998^2 ∧ 998^2 < q ∧ q - p < 998 :=
  ⟨996001, 996011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c999 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 999^2 ∧ 999^2 < q ∧ q - p < 999 :=
  ⟨997991, 998009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H1c1000 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1000^2 ∧ 1000^2 < q ∧ q - p < 1000 :=
  ⟨999983, 1000003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c11 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 11*(11+1) ∧ 11*(11+1) < q ∧ q - p < 11 :=
  ⟨131, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c12 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 12*(12+1) ∧ 12*(12+1) < q ∧ q - p < 12 :=
  ⟨151, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c13 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 13*(13+1) ∧ 13*(13+1) < q ∧ q - p < 13 :=
  ⟨181, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c14 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 14*(14+1) ∧ 14*(14+1) < q ∧ q - p < 14 :=
  ⟨199, 211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c15 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 15*(15+1) ∧ 15*(15+1) < q ∧ q - p < 15 :=
  ⟨239, 241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c16 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 16*(16+1) ∧ 16*(16+1) < q ∧ q - p < 16 :=
  ⟨271, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c17 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 17*(17+1) ∧ 17*(17+1) < q ∧ q - p < 17 :=
  ⟨293, 307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c18 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 18*(18+1) ∧ 18*(18+1) < q ∧ q - p < 18 :=
  ⟨337, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c19 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 19*(19+1) ∧ 19*(19+1) < q ∧ q - p < 19 :=
  ⟨379, 383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c20 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 20*(20+1) ∧ 20*(20+1) < q ∧ q - p < 20 :=
  ⟨419, 421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c21 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 21*(21+1) ∧ 21*(21+1) < q ∧ q - p < 21 :=
  ⟨461, 463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c22 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 22*(22+1) ∧ 22*(22+1) < q ∧ q - p < 22 :=
  ⟨503, 509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c23 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 23*(23+1) ∧ 23*(23+1) < q ∧ q - p < 23 :=
  ⟨547, 557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c24 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 24*(24+1) ∧ 24*(24+1) < q ∧ q - p < 24 :=
  ⟨599, 601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c25 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 25*(25+1) ∧ 25*(25+1) < q ∧ q - p < 25 :=
  ⟨647, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c26 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 26*(26+1) ∧ 26*(26+1) < q ∧ q - p < 26 :=
  ⟨701, 709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c27 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 27*(27+1) ∧ 27*(27+1) < q ∧ q - p < 27 :=
  ⟨751, 757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c28 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 28*(28+1) ∧ 28*(28+1) < q ∧ q - p < 28 :=
  ⟨811, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c29 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 29*(29+1) ∧ 29*(29+1) < q ∧ q - p < 29 :=
  ⟨863, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c30 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 30*(30+1) ∧ 30*(30+1) < q ∧ q - p < 30 :=
  ⟨929, 937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c31 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 31*(31+1) ∧ 31*(31+1) < q ∧ q - p < 31 :=
  ⟨991, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c32 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 32*(32+1) ∧ 32*(32+1) < q ∧ q - p < 32 :=
  ⟨1051, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c33 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 33*(33+1) ∧ 33*(33+1) < q ∧ q - p < 33 :=
  ⟨1117, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c34 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 34*(34+1) ∧ 34*(34+1) < q ∧ q - p < 34 :=
  ⟨1187, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c35 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 35*(35+1) ∧ 35*(35+1) < q ∧ q - p < 35 :=
  ⟨1259, 1277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c36 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 36*(36+1) ∧ 36*(36+1) < q ∧ q - p < 36 :=
  ⟨1327, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c37 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 37*(37+1) ∧ 37*(37+1) < q ∧ q - p < 37 :=
  ⟨1399, 1409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c38 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 38*(38+1) ∧ 38*(38+1) < q ∧ q - p < 38 :=
  ⟨1481, 1483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c39 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 39*(39+1) ∧ 39*(39+1) < q ∧ q - p < 39 :=
  ⟨1559, 1567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c40 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 40*(40+1) ∧ 40*(40+1) < q ∧ q - p < 40 :=
  ⟨1637, 1657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c41 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 41*(41+1) ∧ 41*(41+1) < q ∧ q - p < 41 :=
  ⟨1721, 1723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c42 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 42*(42+1) ∧ 42*(42+1) < q ∧ q - p < 42 :=
  ⟨1801, 1811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c43 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 43*(43+1) ∧ 43*(43+1) < q ∧ q - p < 43 :=
  ⟨1889, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c44 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 44*(44+1) ∧ 44*(44+1) < q ∧ q - p < 44 :=
  ⟨1979, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c45 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 45*(45+1) ∧ 45*(45+1) < q ∧ q - p < 45 :=
  ⟨2069, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c46 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 46*(46+1) ∧ 46*(46+1) < q ∧ q - p < 46 :=
  ⟨2161, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c47 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 47*(47+1) ∧ 47*(47+1) < q ∧ q - p < 47 :=
  ⟨2251, 2267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c48 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 48*(48+1) ∧ 48*(48+1) < q ∧ q - p < 48 :=
  ⟨2351, 2357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c49 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 49*(49+1) ∧ 49*(49+1) < q ∧ q - p < 49 :=
  ⟨2447, 2459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c50 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 50*(50+1) ∧ 50*(50+1) < q ∧ q - p < 50 :=
  ⟨2549, 2551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c51 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 51*(51+1) ∧ 51*(51+1) < q ∧ q - p < 51 :=
  ⟨2647, 2657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c52 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 52*(52+1) ∧ 52*(52+1) < q ∧ q - p < 52 :=
  ⟨2753, 2767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c53 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 53*(53+1) ∧ 53*(53+1) < q ∧ q - p < 53 :=
  ⟨2861, 2879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c54 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 54*(54+1) ∧ 54*(54+1) < q ∧ q - p < 54 :=
  ⟨2969, 2971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c55 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 55*(55+1) ∧ 55*(55+1) < q ∧ q - p < 55 :=
  ⟨3079, 3083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c56 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 56*(56+1) ∧ 56*(56+1) < q ∧ q - p < 56 :=
  ⟨3191, 3203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c57 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 57*(57+1) ∧ 57*(57+1) < q ∧ q - p < 57 :=
  ⟨3301, 3307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c58 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 58*(58+1) ∧ 58*(58+1) < q ∧ q - p < 58 :=
  ⟨3413, 3433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c59 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 59*(59+1) ∧ 59*(59+1) < q ∧ q - p < 59 :=
  ⟨3539, 3541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c60 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 60*(60+1) ∧ 60*(60+1) < q ∧ q - p < 60 :=
  ⟨3659, 3671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c61 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 61*(61+1) ∧ 61*(61+1) < q ∧ q - p < 61 :=
  ⟨3779, 3793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c62 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 62*(62+1) ∧ 62*(62+1) < q ∧ q - p < 62 :=
  ⟨3889, 3907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c63 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 63*(63+1) ∧ 63*(63+1) < q ∧ q - p < 63 :=
  ⟨4027, 4049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c64 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 64*(64+1) ∧ 64*(64+1) < q ∧ q - p < 64 :=
  ⟨4159, 4177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c65 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 65*(65+1) ∧ 65*(65+1) < q ∧ q - p < 65 :=
  ⟨4289, 4297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c66 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 66*(66+1) ∧ 66*(66+1) < q ∧ q - p < 66 :=
  ⟨4421, 4423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c67 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 67*(67+1) ∧ 67*(67+1) < q ∧ q - p < 67 :=
  ⟨4549, 4561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c68 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 68*(68+1) ∧ 68*(68+1) < q ∧ q - p < 68 :=
  ⟨4691, 4703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c69 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 69*(69+1) ∧ 69*(69+1) < q ∧ q - p < 69 :=
  ⟨4817, 4831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c70 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 70*(70+1) ∧ 70*(70+1) < q ∧ q - p < 70 :=
  ⟨4969, 4973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c71 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 71*(71+1) ∧ 71*(71+1) < q ∧ q - p < 71 :=
  ⟨5107, 5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c72 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 72*(72+1) ∧ 72*(72+1) < q ∧ q - p < 72 :=
  ⟨5237, 5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c73 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 73*(73+1) ∧ 73*(73+1) < q ∧ q - p < 73 :=
  ⟨5399, 5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c74 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 74*(74+1) ∧ 74*(74+1) < q ∧ q - p < 74 :=
  ⟨5531, 5557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c75 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 75*(75+1) ∧ 75*(75+1) < q ∧ q - p < 75 :=
  ⟨5693, 5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c76 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 76*(76+1) ∧ 76*(76+1) < q ∧ q - p < 76 :=
  ⟨5851, 5857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c77 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 77*(77+1) ∧ 77*(77+1) < q ∧ q - p < 77 :=
  ⟨5987, 6007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c78 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 78*(78+1) ∧ 78*(78+1) < q ∧ q - p < 78 :=
  ⟨6151, 6163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c79 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 79*(79+1) ∧ 79*(79+1) < q ∧ q - p < 79 :=
  ⟨6317, 6323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c80 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 80*(80+1) ∧ 80*(80+1) < q ∧ q - p < 80 :=
  ⟨6473, 6481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c81 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 81*(81+1) ∧ 81*(81+1) < q ∧ q - p < 81 :=
  ⟨6637, 6653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c82 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 82*(82+1) ∧ 82*(82+1) < q ∧ q - p < 82 :=
  ⟨6803, 6823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c83 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 83*(83+1) ∧ 83*(83+1) < q ∧ q - p < 83 :=
  ⟨6971, 6977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c84 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 84*(84+1) ∧ 84*(84+1) < q ∧ q - p < 84 :=
  ⟨7129, 7151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c85 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 85*(85+1) ∧ 85*(85+1) < q ∧ q - p < 85 :=
  ⟨7309, 7321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c86 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 86*(86+1) ∧ 86*(86+1) < q ∧ q - p < 86 :=
  ⟨7481, 7487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c87 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 87*(87+1) ∧ 87*(87+1) < q ∧ q - p < 87 :=
  ⟨7649, 7669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c88 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 88*(88+1) ∧ 88*(88+1) < q ∧ q - p < 88 :=
  ⟨7829, 7841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c89 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 89*(89+1) ∧ 89*(89+1) < q ∧ q - p < 89 :=
  ⟨8009, 8011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c90 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 90*(90+1) ∧ 90*(90+1) < q ∧ q - p < 90 :=
  ⟨8179, 8191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c91 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 91*(91+1) ∧ 91*(91+1) < q ∧ q - p < 91 :=
  ⟨8369, 8377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c92 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 92*(92+1) ∧ 92*(92+1) < q ∧ q - p < 92 :=
  ⟨8543, 8563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c93 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 93*(93+1) ∧ 93*(93+1) < q ∧ q - p < 93 :=
  ⟨8741, 8747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c94 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 94*(94+1) ∧ 94*(94+1) < q ∧ q - p < 94 :=
  ⟨8929, 8933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c95 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 95*(95+1) ∧ 95*(95+1) < q ∧ q - p < 95 :=
  ⟨9109, 9127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c96 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 96*(96+1) ∧ 96*(96+1) < q ∧ q - p < 96 :=
  ⟨9311, 9319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c97 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 97*(97+1) ∧ 97*(97+1) < q ∧ q - p < 97 :=
  ⟨9497, 9511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c98 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 98*(98+1) ∧ 98*(98+1) < q ∧ q - p < 98 :=
  ⟨9697, 9719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c99 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 99*(99+1) ∧ 99*(99+1) < q ∧ q - p < 99 :=
  ⟨9887, 9901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c100 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 100*(100+1) ∧ 100*(100+1) < q ∧ q - p < 100 :=
  ⟨10099, 10103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c101 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 101*(101+1) ∧ 101*(101+1) < q ∧ q - p < 101 :=
  ⟨10301, 10303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c102 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 102*(102+1) ∧ 102*(102+1) < q ∧ q - p < 102 :=
  ⟨10501, 10513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c103 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 103*(103+1) ∧ 103*(103+1) < q ∧ q - p < 103 :=
  ⟨10711, 10723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c104 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 104*(104+1) ∧ 104*(104+1) < q ∧ q - p < 104 :=
  ⟨10909, 10937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c105 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 105*(105+1) ∧ 105*(105+1) < q ∧ q - p < 105 :=
  ⟨11119, 11131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c106 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 106*(106+1) ∧ 106*(106+1) < q ∧ q - p < 106 :=
  ⟨11329, 11351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c107 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 107*(107+1) ∧ 107*(107+1) < q ∧ q - p < 107 :=
  ⟨11551, 11579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c108 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 108*(108+1) ∧ 108*(108+1) < q ∧ q - p < 108 :=
  ⟨11743, 11777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c109 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 109*(109+1) ∧ 109*(109+1) < q ∧ q - p < 109 :=
  ⟨11987, 12007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c110 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 110*(110+1) ∧ 110*(110+1) < q ∧ q - p < 110 :=
  ⟨12203, 12211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c111 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 111*(111+1) ∧ 111*(111+1) < q ∧ q - p < 111 :=
  ⟨12421, 12433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c112 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 112*(112+1) ∧ 112*(112+1) < q ∧ q - p < 112 :=
  ⟨12653, 12659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c113 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 113*(113+1) ∧ 113*(113+1) < q ∧ q - p < 113 :=
  ⟨12853, 12889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c114 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 114*(114+1) ∧ 114*(114+1) < q ∧ q - p < 114 :=
  ⟨13109, 13121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c115 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 115*(115+1) ∧ 115*(115+1) < q ∧ q - p < 115 :=
  ⟨13339, 13367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c116 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 116*(116+1) ∧ 116*(116+1) < q ∧ q - p < 116 :=
  ⟨13567, 13577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c117 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 117*(117+1) ∧ 117*(117+1) < q ∧ q - p < 117 :=
  ⟨13799, 13807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c118 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 118*(118+1) ∧ 118*(118+1) < q ∧ q - p < 118 :=
  ⟨14033, 14051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c119 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 119*(119+1) ∧ 119*(119+1) < q ∧ q - p < 119 :=
  ⟨14251, 14281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c120 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 120*(120+1) ∧ 120*(120+1) < q ∧ q - p < 120 :=
  ⟨14519, 14533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c121 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 121*(121+1) ∧ 121*(121+1) < q ∧ q - p < 121 :=
  ⟨14759, 14767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c122 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 122*(122+1) ∧ 122*(122+1) < q ∧ q - p < 122 :=
  ⟨14983, 15013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c123 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 123*(123+1) ∧ 123*(123+1) < q ∧ q - p < 123 :=
  ⟨15241, 15259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c124 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 124*(124+1) ∧ 124*(124+1) < q ∧ q - p < 124 :=
  ⟨15497, 15511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c125 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 125*(125+1) ∧ 125*(125+1) < q ∧ q - p < 125 :=
  ⟨15749, 15761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c126 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 126*(126+1) ∧ 126*(126+1) < q ∧ q - p < 126 :=
  ⟨16001, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c127 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 127*(127+1) ∧ 127*(127+1) < q ∧ q - p < 127 :=
  ⟨16253, 16267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c128 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 128*(128+1) ∧ 128*(128+1) < q ∧ q - p < 128 :=
  ⟨16493, 16519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c129 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 129*(129+1) ∧ 129*(129+1) < q ∧ q - p < 129 :=
  ⟨16763, 16787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c130 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 130*(130+1) ∧ 130*(130+1) < q ∧ q - p < 130 :=
  ⟨17029, 17033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c131 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 131*(131+1) ∧ 131*(131+1) < q ∧ q - p < 131 :=
  ⟨17291, 17293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c132 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 132*(132+1) ∧ 132*(132+1) < q ∧ q - p < 132 :=
  ⟨17551, 17569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c133 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 133*(133+1) ∧ 133*(133+1) < q ∧ q - p < 133 :=
  ⟨17807, 17827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c134 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 134*(134+1) ∧ 134*(134+1) < q ∧ q - p < 134 :=
  ⟨18089, 18097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c135 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 135*(135+1) ∧ 135*(135+1) < q ∧ q - p < 135 :=
  ⟨18353, 18367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c136 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 136*(136+1) ∧ 136*(136+1) < q ∧ q - p < 136 :=
  ⟨18617, 18637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c137 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 137*(137+1) ∧ 137*(137+1) < q ∧ q - p < 137 :=
  ⟨18899, 18911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c138 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 138*(138+1) ∧ 138*(138+1) < q ∧ q - p < 138 :=
  ⟨19181, 19183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c139 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 139*(139+1) ∧ 139*(139+1) < q ∧ q - p < 139 :=
  ⟨19457, 19463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c140 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 140*(140+1) ∧ 140*(140+1) < q ∧ q - p < 140 :=
  ⟨19739, 19751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c141 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 141*(141+1) ∧ 141*(141+1) < q ∧ q - p < 141 :=
  ⟨20021, 20023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c142 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 142*(142+1) ∧ 142*(142+1) < q ∧ q - p < 142 :=
  ⟨20297, 20323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c143 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 143*(143+1) ∧ 143*(143+1) < q ∧ q - p < 143 :=
  ⟨20563, 20593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c144 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 144*(144+1) ∧ 144*(144+1) < q ∧ q - p < 144 :=
  ⟨20879, 20887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c145 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 145*(145+1) ∧ 145*(145+1) < q ∧ q - p < 145 :=
  ⟨21169, 21179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c146 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 146*(146+1) ∧ 146*(146+1) < q ∧ q - p < 146 :=
  ⟨21433, 21467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c147 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 147*(147+1) ∧ 147*(147+1) < q ∧ q - p < 147 :=
  ⟨21751, 21757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c148 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 148*(148+1) ∧ 148*(148+1) < q ∧ q - p < 148 :=
  ⟨22051, 22063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c149 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 149*(149+1) ∧ 149*(149+1) < q ∧ q - p < 149 :=
  ⟨22349, 22367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c150 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 150*(150+1) ∧ 150*(150+1) < q ∧ q - p < 150 :=
  ⟨22643, 22651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c151 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 151*(151+1) ∧ 151*(151+1) < q ∧ q - p < 151 :=
  ⟨22943, 22961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c152 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 152*(152+1) ∧ 152*(152+1) < q ∧ q - p < 152 :=
  ⟨23251, 23269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c153 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 153*(153+1) ∧ 153*(153+1) < q ∧ q - p < 153 :=
  ⟨23561, 23563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c154 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 154*(154+1) ∧ 154*(154+1) < q ∧ q - p < 154 :=
  ⟨23869, 23873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c155 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 155*(155+1) ∧ 155*(155+1) < q ∧ q - p < 155 :=
  ⟨24179, 24181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c156 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 156*(156+1) ∧ 156*(156+1) < q ∧ q - p < 156 :=
  ⟨24481, 24499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c157 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 157*(157+1) ∧ 157*(157+1) < q ∧ q - p < 157 :=
  ⟨24799, 24809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c158 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 158*(158+1) ∧ 158*(158+1) < q ∧ q - p < 158 :=
  ⟨25121, 25127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c159 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 159*(159+1) ∧ 159*(159+1) < q ∧ q - p < 159 :=
  ⟨25439, 25447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c160 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 160*(160+1) ∧ 160*(160+1) < q ∧ q - p < 160 :=
  ⟨25759, 25763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c161 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 161*(161+1) ∧ 161*(161+1) < q ∧ q - p < 161 :=
  ⟨26053, 26083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c162 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 162*(162+1) ∧ 162*(162+1) < q ∧ q - p < 162 :=
  ⟨26399, 26407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c163 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 163*(163+1) ∧ 163*(163+1) < q ∧ q - p < 163 :=
  ⟨26731, 26737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c164 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 164*(164+1) ∧ 164*(164+1) < q ∧ q - p < 164 :=
  ⟨27059, 27061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c165 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 165*(165+1) ∧ 165*(165+1) < q ∧ q - p < 165 :=
  ⟨27367, 27397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c166 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 166*(166+1) ∧ 166*(166+1) < q ∧ q - p < 166 :=
  ⟨27701, 27733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c167 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 167*(167+1) ∧ 167*(167+1) < q ∧ q - p < 167 :=
  ⟨28051, 28057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c168 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 168*(168+1) ∧ 168*(168+1) < q ∧ q - p < 168 :=
  ⟨28387, 28393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c169 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 169*(169+1) ∧ 169*(169+1) < q ∧ q - p < 169 :=
  ⟨28729, 28751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c170 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 170*(170+1) ∧ 170*(170+1) < q ∧ q - p < 170 :=
  ⟨29063, 29077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c171 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 171*(171+1) ∧ 171*(171+1) < q ∧ q - p < 171 :=
  ⟨29411, 29423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c172 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 172*(172+1) ∧ 172*(172+1) < q ∧ q - p < 172 :=
  ⟨29753, 29759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c173 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 173*(173+1) ∧ 173*(173+1) < q ∧ q - p < 173 :=
  ⟨30097, 30103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c174 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 174*(174+1) ∧ 174*(174+1) < q ∧ q - p < 174 :=
  ⟨30449, 30467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c175 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 175*(175+1) ∧ 175*(175+1) < q ∧ q - p < 175 :=
  ⟨30781, 30803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c176 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 176*(176+1) ∧ 176*(176+1) < q ∧ q - p < 176 :=
  ⟨31151, 31153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c177 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 177*(177+1) ∧ 177*(177+1) < q ∧ q - p < 177 :=
  ⟨31489, 31511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c178 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 178*(178+1) ∧ 178*(178+1) < q ∧ q - p < 178 :=
  ⟨31859, 31873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c179 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 179*(179+1) ∧ 179*(179+1) < q ∧ q - p < 179 :=
  ⟨32213, 32233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c180 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 180*(180+1) ∧ 180*(180+1) < q ∧ q - p < 180 :=
  ⟨32579, 32587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c181 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 181*(181+1) ∧ 181*(181+1) < q ∧ q - p < 181 :=
  ⟨32941, 32957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c182 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 182*(182+1) ∧ 182*(182+1) < q ∧ q - p < 182 :=
  ⟨33301, 33311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c183 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 183*(183+1) ∧ 183*(183+1) < q ∧ q - p < 183 :=
  ⟨33647, 33679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c184 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 184*(184+1) ∧ 184*(184+1) < q ∧ q - p < 184 :=
  ⟨34039, 34057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c185 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 185*(185+1) ∧ 185*(185+1) < q ∧ q - p < 185 :=
  ⟨34403, 34421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c186 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 186*(186+1) ∧ 186*(186+1) < q ∧ q - p < 186 :=
  ⟨34781, 34807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c187 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 187*(187+1) ∧ 187*(187+1) < q ∧ q - p < 187 :=
  ⟨35153, 35159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c188 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 188*(188+1) ∧ 188*(188+1) < q ∧ q - p < 188 :=
  ⟨35531, 35533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c189 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 189*(189+1) ∧ 189*(189+1) < q ∧ q - p < 189 :=
  ⟨35899, 35911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c190 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 190*(190+1) ∧ 190*(190+1) < q ∧ q - p < 190 :=
  ⟨36277, 36293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c191 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 191*(191+1) ∧ 191*(191+1) < q ∧ q - p < 191 :=
  ⟨36671, 36677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c192 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 192*(192+1) ∧ 192*(192+1) < q ∧ q - p < 192 :=
  ⟨37049, 37057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c193 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 193*(193+1) ∧ 193*(193+1) < q ∧ q - p < 193 :=
  ⟨37441, 37447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c194 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 194*(194+1) ∧ 194*(194+1) < q ∧ q - p < 194 :=
  ⟨37813, 37831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c195 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 195*(195+1) ∧ 195*(195+1) < q ∧ q - p < 195 :=
  ⟨38219, 38231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c196 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 196*(196+1) ∧ 196*(196+1) < q ∧ q - p < 196 :=
  ⟨38611, 38629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c197 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 197*(197+1) ∧ 197*(197+1) < q ∧ q - p < 197 :=
  ⟨38993, 39019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c198 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 198*(198+1) ∧ 198*(198+1) < q ∧ q - p < 198 :=
  ⟨39397, 39409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c199 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 199*(199+1) ∧ 199*(199+1) < q ∧ q - p < 199 :=
  ⟨39799, 39821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c200 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 200*(200+1) ∧ 200*(200+1) < q ∧ q - p < 200 :=
  ⟨40193, 40213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c201 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 201*(201+1) ∧ 201*(201+1) < q ∧ q - p < 201 :=
  ⟨40597, 40609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c202 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 202*(202+1) ∧ 202*(202+1) < q ∧ q - p < 202 :=
  ⟨40993, 41011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c203 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 203*(203+1) ∧ 203*(203+1) < q ∧ q - p < 203 :=
  ⟨41411, 41413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c204 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 204*(204+1) ∧ 204*(204+1) < q ∧ q - p < 204 :=
  ⟨41813, 41843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c205 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 205*(205+1) ∧ 205*(205+1) < q ∧ q - p < 205 :=
  ⟨42227, 42239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c206 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 206*(206+1) ∧ 206*(206+1) < q ∧ q - p < 206 :=
  ⟨42641, 42643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c207 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 207*(207+1) ∧ 207*(207+1) < q ∧ q - p < 207 :=
  ⟨43051, 43063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c208 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 208*(208+1) ∧ 208*(208+1) < q ∧ q - p < 208 :=
  ⟨43457, 43481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c209 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 209*(209+1) ∧ 209*(209+1) < q ∧ q - p < 209 :=
  ⟨43889, 43891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c210 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 210*(210+1) ∧ 210*(210+1) < q ∧ q - p < 210 :=
  ⟨44293, 44351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c211 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 211*(211+1) ∧ 211*(211+1) < q ∧ q - p < 211 :=
  ⟨44729, 44741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c212 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 212*(212+1) ∧ 212*(212+1) < q ∧ q - p < 212 :=
  ⟨45139, 45161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c213 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 213*(213+1) ∧ 213*(213+1) < q ∧ q - p < 213 :=
  ⟨45569, 45587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c214 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 214*(214+1) ∧ 214*(214+1) < q ∧ q - p < 214 :=
  ⟨45989, 46021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c215 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 215*(215+1) ∧ 215*(215+1) < q ∧ q - p < 215 :=
  ⟨46439, 46441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c216 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 216*(216+1) ∧ 216*(216+1) < q ∧ q - p < 216 :=
  ⟨46867, 46877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c217 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 217*(217+1) ∧ 217*(217+1) < q ∧ q - p < 217 :=
  ⟨47303, 47309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c218 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 218*(218+1) ∧ 218*(218+1) < q ∧ q - p < 218 :=
  ⟨47741, 47743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c219 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 219*(219+1) ∧ 219*(219+1) < q ∧ q - p < 219 :=
  ⟨48179, 48187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c220 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 220*(220+1) ∧ 220*(220+1) < q ∧ q - p < 220 :=
  ⟨48619, 48623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c221 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 221*(221+1) ∧ 221*(221+1) < q ∧ q - p < 221 :=
  ⟨49057, 49069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c222 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 222*(222+1) ∧ 222*(222+1) < q ∧ q - p < 222 :=
  ⟨49499, 49523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c223 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 223*(223+1) ∧ 223*(223+1) < q ∧ q - p < 223 :=
  ⟨49943, 49957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c224 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 224*(224+1) ∧ 224*(224+1) < q ∧ q - p < 224 :=
  ⟨50387, 50411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c225 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 225*(225+1) ∧ 225*(225+1) < q ∧ q - p < 225 :=
  ⟨50849, 50857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c226 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 226*(226+1) ∧ 226*(226+1) < q ∧ q - p < 226 :=
  ⟨51287, 51307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c227 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 227*(227+1) ∧ 227*(227+1) < q ∧ q - p < 227 :=
  ⟨51749, 51767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c228 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 228*(228+1) ∧ 228*(228+1) < q ∧ q - p < 228 :=
  ⟨52201, 52223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c229 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 229*(229+1) ∧ 229*(229+1) < q ∧ q - p < 229 :=
  ⟨52667, 52673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c230 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 230*(230+1) ∧ 230*(230+1) < q ∧ q - p < 230 :=
  ⟨53129, 53147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c231 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 231*(231+1) ∧ 231*(231+1) < q ∧ q - p < 231 :=
  ⟨53591, 53593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c232 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 232*(232+1) ∧ 232*(232+1) < q ∧ q - p < 232 :=
  ⟨54049, 54059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c233 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 233*(233+1) ∧ 233*(233+1) < q ∧ q - p < 233 :=
  ⟨54521, 54539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c234 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 234*(234+1) ∧ 234*(234+1) < q ∧ q - p < 234 :=
  ⟨54983, 55001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c235 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 235*(235+1) ∧ 235*(235+1) < q ∧ q - p < 235 :=
  ⟨55457, 55469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c236 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 236*(236+1) ∧ 236*(236+1) < q ∧ q - p < 236 :=
  ⟨55931, 55933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c237 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 237*(237+1) ∧ 237*(237+1) < q ∧ q - p < 237 :=
  ⟨56401, 56417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c238 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 238*(238+1) ∧ 238*(238+1) < q ∧ q - p < 238 :=
  ⟨56873, 56891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c239 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 239*(239+1) ∧ 239*(239+1) < q ∧ q - p < 239 :=
  ⟨57349, 57367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c240 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 240*(240+1) ∧ 240*(240+1) < q ∧ q - p < 240 :=
  ⟨57839, 57847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c241 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 241*(241+1) ∧ 241*(241+1) < q ∧ q - p < 241 :=
  ⟨58321, 58337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c242 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 242*(242+1) ∧ 242*(242+1) < q ∧ q - p < 242 :=
  ⟨58789, 58831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c243 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 243*(243+1) ∧ 243*(243+1) < q ∧ q - p < 243 :=
  ⟨59281, 59333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c244 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 244*(244+1) ∧ 244*(244+1) < q ∧ q - p < 244 :=
  ⟨59779, 59791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c245 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 245*(245+1) ∧ 245*(245+1) < q ∧ q - p < 245 :=
  ⟨60259, 60271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c246 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 246*(246+1) ∧ 246*(246+1) < q ∧ q - p < 246 :=
  ⟨60761, 60763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c247 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 247*(247+1) ∧ 247*(247+1) < q ∧ q - p < 247 :=
  ⟨61253, 61261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c248 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 248*(248+1) ∧ 248*(248+1) < q ∧ q - p < 248 :=
  ⟨61751, 61757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c249 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 249*(249+1) ∧ 249*(249+1) < q ∧ q - p < 249 :=
  ⟨62233, 62273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c250 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 250*(250+1) ∧ 250*(250+1) < q ∧ q - p < 250 :=
  ⟨62743, 62753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c251 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 251*(251+1) ∧ 251*(251+1) < q ∧ q - p < 251 :=
  ⟨63247, 63277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c252 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 252*(252+1) ∧ 252*(252+1) < q ∧ q - p < 252 :=
  ⟨63743, 63761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c253 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 253*(253+1) ∧ 253*(253+1) < q ∧ q - p < 253 :=
  ⟨64237, 64271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c254 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 254*(254+1) ∧ 254*(254+1) < q ∧ q - p < 254 :=
  ⟨64763, 64781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c255 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 255*(255+1) ∧ 255*(255+1) < q ∧ q - p < 255 :=
  ⟨65269, 65287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c256 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 256*(256+1) ∧ 256*(256+1) < q ∧ q - p < 256 :=
  ⟨65789, 65809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c257 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 257*(257+1) ∧ 257*(257+1) < q ∧ q - p < 257 :=
  ⟨66301, 66337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c258 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 258*(258+1) ∧ 258*(258+1) < q ∧ q - p < 258 :=
  ⟨66821, 66841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c259 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 259*(259+1) ∧ 259*(259+1) < q ∧ q - p < 259 :=
  ⟨67339, 67343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c260 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 260*(260+1) ∧ 260*(260+1) < q ∧ q - p < 260 :=
  ⟨67853, 67867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c261 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 261*(261+1) ∧ 261*(261+1) < q ∧ q - p < 261 :=
  ⟨68371, 68389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c262 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 262*(262+1) ∧ 262*(262+1) < q ∧ q - p < 262 :=
  ⟨68903, 68909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c263 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 263*(263+1) ∧ 263*(263+1) < q ∧ q - p < 263 :=
  ⟨69431, 69439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c264 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 264*(264+1) ∧ 264*(264+1) < q ∧ q - p < 264 :=
  ⟨69959, 69991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c265 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 265*(265+1) ∧ 265*(265+1) < q ∧ q - p < 265 :=
  ⟨70489, 70501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c266 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 266*(266+1) ∧ 266*(266+1) < q ∧ q - p < 266 :=
  ⟨71011, 71023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c267 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 267*(267+1) ∧ 267*(267+1) < q ∧ q - p < 267 :=
  ⟨71551, 71563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c268 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 268*(268+1) ∧ 268*(268+1) < q ∧ q - p < 268 :=
  ⟨72091, 72101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c269 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 269*(269+1) ∧ 269*(269+1) < q ∧ q - p < 269 :=
  ⟨72623, 72643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c270 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 270*(270+1) ∧ 270*(270+1) < q ∧ q - p < 270 :=
  ⟨73141, 73181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c271 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 271*(271+1) ∧ 271*(271+1) < q ∧ q - p < 271 :=
  ⟨73709, 73721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c272 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 272*(272+1) ∧ 272*(272+1) < q ∧ q - p < 272 :=
  ⟨74231, 74257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c273 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 273*(273+1) ∧ 273*(273+1) < q ∧ q - p < 273 :=
  ⟨74797, 74821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c274 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 274*(274+1) ∧ 274*(274+1) < q ∧ q - p < 274 :=
  ⟨75347, 75353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c275 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 275*(275+1) ∧ 275*(275+1) < q ∧ q - p < 275 :=
  ⟨75883, 75913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c276 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 276*(276+1) ∧ 276*(276+1) < q ∧ q - p < 276 :=
  ⟨76441, 76463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c277 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 277*(277+1) ∧ 277*(277+1) < q ∧ q - p < 277 :=
  ⟨77003, 77017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c278 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 278*(278+1) ∧ 278*(278+1) < q ∧ q - p < 278 :=
  ⟨77557, 77563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c279 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 279*(279+1) ∧ 279*(279+1) < q ∧ q - p < 279 :=
  ⟨78101, 78121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c280 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 280*(280+1) ∧ 280*(280+1) < q ∧ q - p < 280 :=
  ⟨78653, 78691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c281 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 281*(281+1) ∧ 281*(281+1) < q ∧ q - p < 281 :=
  ⟨79241, 79259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c282 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 282*(282+1) ∧ 282*(282+1) < q ∧ q - p < 282 :=
  ⟨79801, 79811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c283 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 283*(283+1) ∧ 283*(283+1) < q ∧ q - p < 283 :=
  ⟨80369, 80387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c284 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 284*(284+1) ∧ 284*(284+1) < q ∧ q - p < 284 :=
  ⟨80933, 80953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c285 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 285*(285+1) ∧ 285*(285+1) < q ∧ q - p < 285 :=
  ⟨81509, 81517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c286 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 286*(286+1) ∧ 286*(286+1) < q ∧ q - p < 286 :=
  ⟨82073, 82129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c287 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 287*(287+1) ∧ 287*(287+1) < q ∧ q - p < 287 :=
  ⟨82651, 82657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c288 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 288*(288+1) ∧ 288*(288+1) < q ∧ q - p < 288 :=
  ⟨83231, 83233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c289 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 289*(289+1) ∧ 289*(289+1) < q ∧ q - p < 289 :=
  ⟨83791, 83813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c290 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 290*(290+1) ∧ 290*(290+1) < q ∧ q - p < 290 :=
  ⟨84389, 84391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c291 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 291*(291+1) ∧ 291*(291+1) < q ∧ q - p < 291 :=
  ⟨84967, 84977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c292 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 292*(292+1) ∧ 292*(292+1) < q ∧ q - p < 292 :=
  ⟨85549, 85571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c293 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 293*(293+1) ∧ 293*(293+1) < q ∧ q - p < 293 :=
  ⟨86137, 86143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c294 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 294*(294+1) ∧ 294*(294+1) < q ∧ q - p < 294 :=
  ⟨86729, 86743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c295 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 295*(295+1) ∧ 295*(295+1) < q ∧ q - p < 295 :=
  ⟨87317, 87323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c296 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 296*(296+1) ∧ 296*(296+1) < q ∧ q - p < 296 :=
  ⟨87911, 87917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c297 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 297*(297+1) ∧ 297*(297+1) < q ∧ q - p < 297 :=
  ⟨88499, 88513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c298 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 298*(298+1) ∧ 298*(298+1) < q ∧ q - p < 298 :=
  ⟨89101, 89107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c299 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 299*(299+1) ∧ 299*(299+1) < q ∧ q - p < 299 :=
  ⟨89689, 89753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c300 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 300*(300+1) ∧ 300*(300+1) < q ∧ q - p < 300 :=
  ⟨90289, 90313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c301 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 301*(301+1) ∧ 301*(301+1) < q ∧ q - p < 301 :=
  ⟨90901, 90907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c302 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 302*(302+1) ∧ 302*(302+1) < q ∧ q - p < 302 :=
  ⟨91499, 91513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c303 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 303*(303+1) ∧ 303*(303+1) < q ∧ q - p < 303 :=
  ⟨92111, 92119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c304 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 304*(304+1) ∧ 304*(304+1) < q ∧ q - p < 304 :=
  ⟨92717, 92723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c305 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 305*(305+1) ∧ 305*(305+1) < q ∧ q - p < 305 :=
  ⟨93329, 93337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c306 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 306*(306+1) ∧ 306*(306+1) < q ∧ q - p < 306 :=
  ⟨93941, 93949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c307 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 307*(307+1) ∧ 307*(307+1) < q ∧ q - p < 307 :=
  ⟨94547, 94559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c308 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 308*(308+1) ∧ 308*(308+1) < q ∧ q - p < 308 :=
  ⟨95153, 95177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c309 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 309*(309+1) ∧ 309*(309+1) < q ∧ q - p < 309 :=
  ⟨95789, 95791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c310 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 310*(310+1) ∧ 310*(310+1) < q ∧ q - p < 310 :=
  ⟨96401, 96419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c311 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 311*(311+1) ∧ 311*(311+1) < q ∧ q - p < 311 :=
  ⟨97021, 97039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c312 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 312*(312+1) ∧ 312*(312+1) < q ∧ q - p < 312 :=
  ⟨97651, 97673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c313 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 313*(313+1) ∧ 313*(313+1) < q ∧ q - p < 313 :=
  ⟨98269, 98297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c314 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 314*(314+1) ∧ 314*(314+1) < q ∧ q - p < 314 :=
  ⟨98909, 98911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c315 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 315*(315+1) ∧ 315*(315+1) < q ∧ q - p < 315 :=
  ⟨99529, 99551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c316 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 316*(316+1) ∧ 316*(316+1) < q ∧ q - p < 316 :=
  ⟨100169, 100183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c317 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 317*(317+1) ∧ 317*(317+1) < q ∧ q - p < 317 :=
  ⟨100801, 100811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c318 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 318*(318+1) ∧ 318*(318+1) < q ∧ q - p < 318 :=
  ⟨101429, 101449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c319 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 319*(319+1) ∧ 319*(319+1) < q ∧ q - p < 319 :=
  ⟨102079, 102101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c320 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 320*(320+1) ∧ 320*(320+1) < q ∧ q - p < 320 :=
  ⟨102701, 102761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c321 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 321*(321+1) ∧ 321*(321+1) < q ∧ q - p < 321 :=
  ⟨103357, 103387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c322 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 322*(322+1) ∧ 322*(322+1) < q ∧ q - p < 322 :=
  ⟨104003, 104009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c323 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 323*(323+1) ∧ 323*(323+1) < q ∧ q - p < 323 :=
  ⟨104651, 104659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c324 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 324*(324+1) ∧ 324*(324+1) < q ∧ q - p < 324 :=
  ⟨105277, 105319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c325 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 325*(325+1) ∧ 325*(325+1) < q ∧ q - p < 325 :=
  ⟨105943, 105953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c326 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 326*(326+1) ∧ 326*(326+1) < q ∧ q - p < 326 :=
  ⟨106591, 106619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c327 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 327*(327+1) ∧ 327*(327+1) < q ∧ q - p < 327 :=
  ⟨107251, 107269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c328 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 328*(328+1) ∧ 328*(328+1) < q ∧ q - p < 328 :=
  ⟨107903, 107923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c329 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 329*(329+1) ∧ 329*(329+1) < q ∧ q - p < 329 :=
  ⟨108557, 108571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c330 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 330*(330+1) ∧ 330*(330+1) < q ∧ q - p < 330 :=
  ⟨109229, 109253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c331 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 331*(331+1) ∧ 331*(331+1) < q ∧ q - p < 331 :=
  ⟨109891, 109897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c332 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 332*(332+1) ∧ 332*(332+1) < q ∧ q - p < 332 :=
  ⟨110543, 110557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c333 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 333*(333+1) ∧ 333*(333+1) < q ∧ q - p < 333 :=
  ⟨111217, 111227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c334 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 334*(334+1) ∧ 334*(334+1) < q ∧ q - p < 334 :=
  ⟨111871, 111893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c335 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 335*(335+1) ∧ 335*(335+1) < q ∧ q - p < 335 :=
  ⟨112559, 112571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c336 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 336*(336+1) ∧ 336*(336+1) < q ∧ q - p < 336 :=
  ⟨113227, 113233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c337 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 337*(337+1) ∧ 337*(337+1) < q ∧ q - p < 337 :=
  ⟨113903, 113909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c338 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 338*(338+1) ∧ 338*(338+1) < q ∧ q - p < 338 :=
  ⟨114577, 114593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c339 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 339*(339+1) ∧ 339*(339+1) < q ∧ q - p < 339 :=
  ⟨115259, 115279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c340 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 340*(340+1) ∧ 340*(340+1) < q ∧ q - p < 340 :=
  ⟨115933, 115963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c341 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 341*(341+1) ∧ 341*(341+1) < q ∧ q - p < 341 :=
  ⟨116593, 116639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c342 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 342*(342+1) ∧ 342*(342+1) < q ∧ q - p < 342 :=
  ⟨117281, 117307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c343 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 343*(343+1) ∧ 343*(343+1) < q ∧ q - p < 343 :=
  ⟨117991, 118033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c344 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 344*(344+1) ∧ 344*(344+1) < q ∧ q - p < 344 :=
  ⟨118673, 118681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c345 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 345*(345+1) ∧ 345*(345+1) < q ∧ q - p < 345 :=
  ⟨119363, 119389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c346 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 346*(346+1) ∧ 346*(346+1) < q ∧ q - p < 346 :=
  ⟨120049, 120067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c347 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 347*(347+1) ∧ 347*(347+1) < q ∧ q - p < 347 :=
  ⟨120749, 120763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c348 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 348*(348+1) ∧ 348*(348+1) < q ∧ q - p < 348 :=
  ⟨121447, 121453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c349 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 349*(349+1) ∧ 349*(349+1) < q ∧ q - p < 349 :=
  ⟨122149, 122167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c350 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 350*(350+1) ∧ 350*(350+1) < q ∧ q - p < 350 :=
  ⟨122849, 122861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c351 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 351*(351+1) ∧ 351*(351+1) < q ∧ q - p < 351 :=
  ⟨123551, 123553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c352 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 352*(352+1) ∧ 352*(352+1) < q ∧ q - p < 352 :=
  ⟨124249, 124277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c353 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 353*(353+1) ∧ 353*(353+1) < q ∧ q - p < 353 :=
  ⟨124951, 124979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c354 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 354*(354+1) ∧ 354*(354+1) < q ∧ q - p < 354 :=
  ⟨125669, 125683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c355 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 355*(355+1) ∧ 355*(355+1) < q ∧ q - p < 355 :=
  ⟨126359, 126397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c356 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 356*(356+1) ∧ 356*(356+1) < q ∧ q - p < 356 :=
  ⟨127081, 127103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c357 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 357*(357+1) ∧ 357*(357+1) < q ∧ q - p < 357 :=
  ⟨127781, 127807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c358 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 358*(358+1) ∧ 358*(358+1) < q ∧ q - p < 358 :=
  ⟨128521, 128549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c359 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 359*(359+1) ∧ 359*(359+1) < q ∧ q - p < 359 :=
  ⟨129229, 129263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c360 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 360*(360+1) ∧ 360*(360+1) < q ∧ q - p < 360 :=
  ⟨129959, 129967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c361 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 361*(361+1) ∧ 361*(361+1) < q ∧ q - p < 361 :=
  ⟨130681, 130687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c362 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 362*(362+1) ∧ 362*(362+1) < q ∧ q - p < 362 :=
  ⟨131381, 131413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c363 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 363*(363+1) ∧ 363*(363+1) < q ∧ q - p < 363 :=
  ⟨132113, 132137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c364 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 364*(364+1) ∧ 364*(364+1) < q ∧ q - p < 364 :=
  ⟨132859, 132863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c365 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 365*(365+1) ∧ 365*(365+1) < q ∧ q - p < 365 :=
  ⟨133583, 133597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c366 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 366*(366+1) ∧ 366*(366+1) < q ∧ q - p < 366 :=
  ⟨134293, 134327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c367 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 367*(367+1) ∧ 367*(367+1) < q ∧ q - p < 367 :=
  ⟨135049, 135059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c368 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 368*(368+1) ∧ 368*(368+1) < q ∧ q - p < 368 :=
  ⟨135787, 135799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c369 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 369*(369+1) ∧ 369*(369+1) < q ∧ q - p < 369 :=
  ⟨136523, 136531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c370 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 370*(370+1) ∧ 370*(370+1) < q ∧ q - p < 370 :=
  ⟨137251, 137273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c371 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 371*(371+1) ∧ 371*(371+1) < q ∧ q - p < 371 :=
  ⟨138007, 138041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c372 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 372*(372+1) ∧ 372*(372+1) < q ∧ q - p < 372 :=
  ⟨138739, 138763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c373 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 373*(373+1) ∧ 373*(373+1) < q ∧ q - p < 373 :=
  ⟨139501, 139511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c374 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 374*(374+1) ∧ 374*(374+1) < q ∧ q - p < 374 :=
  ⟨140249, 140263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c375 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 375*(375+1) ∧ 375*(375+1) < q ∧ q - p < 375 :=
  ⟨140989, 141023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c376 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 376*(376+1) ∧ 376*(376+1) < q ∧ q - p < 376 :=
  ⟨141731, 141761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c377 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 377*(377+1) ∧ 377*(377+1) < q ∧ q - p < 377 :=
  ⟨142501, 142529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c378 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 378*(378+1) ∧ 378*(378+1) < q ∧ q - p < 378 :=
  ⟨143261, 143263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c379 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 379*(379+1) ∧ 379*(379+1) < q ∧ q - p < 379 :=
  ⟨144013, 144031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c380 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 380*(380+1) ∧ 380*(380+1) < q ∧ q - p < 380 :=
  ⟨144779, 144791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c381 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 381*(381+1) ∧ 381*(381+1) < q ∧ q - p < 381 :=
  ⟨145531, 145543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c382 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 382*(382+1) ∧ 382*(382+1) < q ∧ q - p < 382 :=
  ⟨146299, 146309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c383 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 383*(383+1) ∧ 383*(383+1) < q ∧ q - p < 383 :=
  ⟨147047, 147073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c384 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 384*(384+1) ∧ 384*(384+1) < q ∧ q - p < 384 :=
  ⟨147827, 147853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c385 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 385*(385+1) ∧ 385*(385+1) < q ∧ q - p < 385 :=
  ⟨148609, 148627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c386 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 386*(386+1) ∧ 386*(386+1) < q ∧ q - p < 386 :=
  ⟨149381, 149393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c387 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 387*(387+1) ∧ 387*(387+1) < q ∧ q - p < 387 :=
  ⟨150151, 150169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c388 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 388*(388+1) ∧ 388*(388+1) < q ∧ q - p < 388 :=
  ⟨150929, 150959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c389 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 389*(389+1) ∧ 389*(389+1) < q ∧ q - p < 389 :=
  ⟨151703, 151717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c390 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 390*(390+1) ∧ 390*(390+1) < q ∧ q - p < 390 :=
  ⟨152461, 152501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c391 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 391*(391+1) ∧ 391*(391+1) < q ∧ q - p < 391 :=
  ⟨153271, 153277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c392 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 392*(392+1) ∧ 392*(392+1) < q ∧ q - p < 392 :=
  ⟨154043, 154057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c393 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 393*(393+1) ∧ 393*(393+1) < q ∧ q - p < 393 :=
  ⟨154841, 154849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c394 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 394*(394+1) ∧ 394*(394+1) < q ∧ q - p < 394 :=
  ⟨155627, 155653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c395 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 395*(395+1) ∧ 395*(395+1) < q ∧ q - p < 395 :=
  ⟨156419, 156421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c396 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 396*(396+1) ∧ 396*(396+1) < q ∧ q - p < 396 :=
  ⟨157211, 157217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c397 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 397*(397+1) ∧ 397*(397+1) < q ∧ q - p < 397 :=
  ⟨158003, 158009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c398 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 398*(398+1) ∧ 398*(398+1) < q ∧ q - p < 398 :=
  ⟨158791, 158803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c399 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 399*(399+1) ∧ 399*(399+1) < q ∧ q - p < 399 :=
  ⟨159589, 159617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c400 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 400*(400+1) ∧ 400*(400+1) < q ∧ q - p < 400 :=
  ⟨160397, 160403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c401 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 401*(401+1) ∧ 401*(401+1) < q ∧ q - p < 401 :=
  ⟨161201, 161221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c402 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 402*(402+1) ∧ 402*(402+1) < q ∧ q - p < 402 :=
  ⟨161999, 162007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c403 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 403*(403+1) ∧ 403*(403+1) < q ∧ q - p < 403 :=
  ⟨162791, 162821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c404 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 404*(404+1) ∧ 404*(404+1) < q ∧ q - p < 404 :=
  ⟨163613, 163621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c405 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 405*(405+1) ∧ 405*(405+1) < q ∧ q - p < 405 :=
  ⟨164429, 164431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c406 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 406*(406+1) ∧ 406*(406+1) < q ∧ q - p < 406 :=
  ⟨165233, 165247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c407 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 407*(407+1) ∧ 407*(407+1) < q ∧ q - p < 407 :=
  ⟨166043, 166063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c408 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 408*(408+1) ∧ 408*(408+1) < q ∧ q - p < 408 :=
  ⟨166871, 166909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c409 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 409*(409+1) ∧ 409*(409+1) < q ∧ q - p < 409 :=
  ⟨167683, 167711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c410 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 410*(410+1) ∧ 410*(410+1) < q ∧ q - p < 410 :=
  ⟨168499, 168523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c411 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 411*(411+1) ∧ 411*(411+1) < q ∧ q - p < 411 :=
  ⟨169327, 169339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c412 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 412*(412+1) ∧ 412*(412+1) < q ∧ q - p < 412 :=
  ⟨170141, 170167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c413 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 413*(413+1) ∧ 413*(413+1) < q ∧ q - p < 413 :=
  ⟨170971, 171007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c414 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 414*(414+1) ∧ 414*(414+1) < q ∧ q - p < 414 :=
  ⟨171803, 171811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c415 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 415*(415+1) ∧ 415*(415+1) < q ∧ q - p < 415 :=
  ⟨172633, 172643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c416 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 416*(416+1) ∧ 416*(416+1) < q ∧ q - p < 416 :=
  ⟨173431, 173473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c417 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 417*(417+1) ∧ 417*(417+1) < q ∧ q - p < 417 :=
  ⟨174299, 174311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c418 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 418*(418+1) ∧ 418*(418+1) < q ∧ q - p < 418 :=
  ⟨175141, 175211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c419 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 419*(419+1) ∧ 419*(419+1) < q ∧ q - p < 419 :=
  ⟨175979, 175991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c420 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 420*(420+1) ∧ 420*(420+1) < q ∧ q - p < 420 :=
  ⟨176819, 176849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c421 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 421*(421+1) ∧ 421*(421+1) < q ∧ q - p < 421 :=
  ⟨177647, 177677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c422 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 422*(422+1) ∧ 422*(422+1) < q ∧ q - p < 422 :=
  ⟨178501, 178513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c423 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 423*(423+1) ∧ 423*(423+1) < q ∧ q - p < 423 :=
  ⟨179351, 179357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c424 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 424*(424+1) ∧ 424*(424+1) < q ∧ q - p < 424 :=
  ⟨180181, 180211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c425 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 425*(425+1) ∧ 425*(425+1) < q ∧ q - p < 425 :=
  ⟨181039, 181061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c426 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 426*(426+1) ∧ 426*(426+1) < q ∧ q - p < 426 :=
  ⟨181891, 181903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c427 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 427*(427+1) ∧ 427*(427+1) < q ∧ q - p < 427 :=
  ⟨182747, 182773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c428 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 428*(428+1) ∧ 428*(428+1) < q ∧ q - p < 428 :=
  ⟨183611, 183637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c429 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 429*(429+1) ∧ 429*(429+1) < q ∧ q - p < 429 :=
  ⟨184463, 184477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c430 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 430*(430+1) ∧ 430*(430+1) < q ∧ q - p < 430 :=
  ⟨185327, 185359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c431 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 431*(431+1) ∧ 431*(431+1) < q ∧ q - p < 431 :=
  ⟨186191, 186211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c432 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 432*(432+1) ∧ 432*(432+1) < q ∧ q - p < 432 :=
  ⟨187049, 187067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c433 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 433*(433+1) ∧ 433*(433+1) < q ∧ q - p < 433 :=
  ⟨187921, 187927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c434 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 434*(434+1) ∧ 434*(434+1) < q ∧ q - p < 434 :=
  ⟨188779, 188791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c435 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 435*(435+1) ∧ 435*(435+1) < q ∧ q - p < 435 :=
  ⟨189653, 189661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c436 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 436*(436+1) ∧ 436*(436+1) < q ∧ q - p < 436 :=
  ⟨190529, 190537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c437 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 437*(437+1) ∧ 437*(437+1) < q ∧ q - p < 437 :=
  ⟨191353, 191413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c438 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 438*(438+1) ∧ 438*(438+1) < q ∧ q - p < 438 :=
  ⟨192271, 192307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c439 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 439*(439+1) ∧ 439*(439+1) < q ∧ q - p < 439 :=
  ⟨193153, 193163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c440 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 440*(440+1) ∧ 440*(440+1) < q ∧ q - p < 440 :=
  ⟨194027, 194057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c441 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 441*(441+1) ∧ 441*(441+1) < q ∧ q - p < 441 :=
  ⟨194917, 194933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c442 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 442*(442+1) ∧ 442*(442+1) < q ∧ q - p < 442 :=
  ⟨195791, 195809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c443 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 443*(443+1) ∧ 443*(443+1) < q ∧ q - p < 443 :=
  ⟨196687, 196699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c444 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 444*(444+1) ∧ 444*(444+1) < q ∧ q - p < 444 :=
  ⟨197573, 197597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c445 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 445*(445+1) ∧ 445*(445+1) < q ∧ q - p < 445 :=
  ⟨198469, 198479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c446 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 446*(446+1) ∧ 446*(446+1) < q ∧ q - p < 446 :=
  ⟨199357, 199373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c447 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 447*(447+1) ∧ 447*(447+1) < q ∧ q - p < 447 :=
  ⟨200237, 200257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c448 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 448*(448+1) ∧ 448*(448+1) < q ∧ q - p < 448 :=
  ⟨201151, 201163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c449 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 449*(449+1) ∧ 449*(449+1) < q ∧ q - p < 449 :=
  ⟨202049, 202061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c450 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 450*(450+1) ∧ 450*(450+1) < q ∧ q - p < 450 :=
  ⟨202949, 202967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c451 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 451*(451+1) ∧ 451*(451+1) < q ∧ q - p < 451 :=
  ⟨203843, 203857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c452 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 452*(452+1) ∧ 452*(452+1) < q ∧ q - p < 452 :=
  ⟨204751, 204781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c453 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 453*(453+1) ∧ 453*(453+1) < q ∧ q - p < 453 :=
  ⟨205661, 205663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c454 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 454*(454+1) ∧ 454*(454+1) < q ∧ q - p < 454 :=
  ⟨206551, 206593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c455 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 455*(455+1) ∧ 455*(455+1) < q ∧ q - p < 455 :=
  ⟨207479, 207481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c456 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 456*(456+1) ∧ 456*(456+1) < q ∧ q - p < 456 :=
  ⟨208391, 208393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c457 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 457*(457+1) ∧ 457*(457+1) < q ∧ q - p < 457 :=
  ⟨209299, 209311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c458 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 458*(458+1) ∧ 458*(458+1) < q ∧ q - p < 458 :=
  ⟨210209, 210229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c459 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 459*(459+1) ∧ 459*(459+1) < q ∧ q - p < 459 :=
  ⟨211129, 211151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c460 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 460*(460+1) ∧ 460*(460+1) < q ∧ q - p < 460 :=
  ⟨212057, 212081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c461 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 461*(461+1) ∧ 461*(461+1) < q ∧ q - p < 461 :=
  ⟨212981, 212987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c462 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 462*(462+1) ∧ 462*(462+1) < q ∧ q - p < 462 :=
  ⟨213901, 213919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c463 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 463*(463+1) ∧ 463*(463+1) < q ∧ q - p < 463 :=
  ⟨214831, 214849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c464 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 464*(464+1) ∧ 464*(464+1) < q ∧ q - p < 464 :=
  ⟨215753, 215767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c465 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 465*(465+1) ∧ 465*(465+1) < q ∧ q - p < 465 :=
  ⟨216679, 216703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c466 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 466*(466+1) ∧ 466*(466+1) < q ∧ q - p < 466 :=
  ⟨217619, 217643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c467 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 467*(467+1) ∧ 467*(467+1) < q ∧ q - p < 467 :=
  ⟨218551, 218579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c468 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 468*(468+1) ∧ 468*(468+1) < q ∧ q - p < 468 :=
  ⟨219491, 219503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c469 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 469*(469+1) ∧ 469*(469+1) < q ∧ q - p < 469 :=
  ⟨220421, 220447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c470 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 470*(470+1) ∧ 470*(470+1) < q ∧ q - p < 470 :=
  ⟨221327, 221393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c471 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 471*(471+1) ∧ 471*(471+1) < q ∧ q - p < 471 :=
  ⟨222311, 222317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c472 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 472*(472+1) ∧ 472*(472+1) < q ∧ q - p < 472 :=
  ⟨223253, 223259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c473 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 473*(473+1) ∧ 473*(473+1) < q ∧ q - p < 473 :=
  ⟨224201, 224209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c474 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 474*(474+1) ∧ 474*(474+1) < q ∧ q - p < 474 :=
  ⟨225149, 225157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c475 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 475*(475+1) ∧ 475*(475+1) < q ∧ q - p < 475 :=
  ⟨226099, 226103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c476 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 476*(476+1) ∧ 476*(476+1) < q ∧ q - p < 476 :=
  ⟨227027, 227053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c477 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 477*(477+1) ∧ 477*(477+1) < q ∧ q - p < 477 :=
  ⟨227993, 228013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c478 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 478*(478+1) ∧ 478*(478+1) < q ∧ q - p < 478 :=
  ⟨228961, 228983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c479 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 479*(479+1) ∧ 479*(479+1) < q ∧ q - p < 479 :=
  ⟨229903, 229937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c480 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 480*(480+1) ∧ 480*(480+1) < q ∧ q - p < 480 :=
  ⟨230873, 230891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c481 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 481*(481+1) ∧ 481*(481+1) < q ∧ q - p < 481 :=
  ⟨231841, 231859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c482 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 482*(482+1) ∧ 482*(482+1) < q ∧ q - p < 482 :=
  ⟨232801, 232811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c483 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 483*(483+1) ∧ 483*(483+1) < q ∧ q - p < 483 :=
  ⟨233759, 233777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c484 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 484*(484+1) ∧ 484*(484+1) < q ∧ q - p < 484 :=
  ⟨234733, 234743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c485 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 485*(485+1) ∧ 485*(485+1) < q ∧ q - p < 485 :=
  ⟨235699, 235723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c486 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 486*(486+1) ∧ 486*(486+1) < q ∧ q - p < 486 :=
  ⟨236681, 236699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c487 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 487*(487+1) ∧ 487*(487+1) < q ∧ q - p < 487 :=
  ⟨237631, 237673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c488 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 488*(488+1) ∧ 488*(488+1) < q ∧ q - p < 488 :=
  ⟨238627, 238639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c489 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 489*(489+1) ∧ 489*(489+1) < q ∧ q - p < 489 :=
  ⟨239597, 239611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c490 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 490*(490+1) ∧ 490*(490+1) < q ∧ q - p < 490 :=
  ⟨240589, 240599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c491 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 491*(491+1) ∧ 491*(491+1) < q ∧ q - p < 491 :=
  ⟨241567, 241589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c492 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 492*(492+1) ∧ 492*(492+1) < q ∧ q - p < 492 :=
  ⟨242551, 242591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c493 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 493*(493+1) ∧ 493*(493+1) < q ∧ q - p < 493 :=
  ⟨243539, 243553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c494 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 494*(494+1) ∧ 494*(494+1) < q ∧ q - p < 494 :=
  ⟨244529, 244547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c495 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 495*(495+1) ∧ 495*(495+1) < q ∧ q - p < 495 :=
  ⟨245519, 245521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c496 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 496*(496+1) ∧ 496*(496+1) < q ∧ q - p < 496 :=
  ⟨246511, 246523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c497 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 497*(497+1) ∧ 497*(497+1) < q ∧ q - p < 497 :=
  ⟨247501, 247519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c498 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 498*(498+1) ∧ 498*(498+1) < q ∧ q - p < 498 :=
  ⟨248483, 248509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c499 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 499*(499+1) ∧ 499*(499+1) < q ∧ q - p < 499 :=
  ⟨249499, 249503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c500 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 500*(500+1) ∧ 500*(500+1) < q ∧ q - p < 500 :=
  ⟨250499, 250501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c501 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 501*(501+1) ∧ 501*(501+1) < q ∧ q - p < 501 :=
  ⟨251501, 251513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c502 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 502*(502+1) ∧ 502*(502+1) < q ∧ q - p < 502 :=
  ⟨252481, 252509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c503 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 503*(503+1) ∧ 503*(503+1) < q ∧ q - p < 503 :=
  ⟨253507, 253531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c504 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 504*(504+1) ∧ 504*(504+1) < q ∧ q - p < 504 :=
  ⟨254519, 254537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c505 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 505*(505+1) ∧ 505*(505+1) < q ∧ q - p < 505 :=
  ⟨255523, 255551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c506 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 506*(506+1) ∧ 506*(506+1) < q ∧ q - p < 506 :=
  ⟨256541, 256561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c507 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 507*(507+1) ∧ 507*(507+1) < q ∧ q - p < 507 :=
  ⟨257539, 257561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c508 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 508*(508+1) ∧ 508*(508+1) < q ∧ q - p < 508 :=
  ⟨258569, 258581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c509 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 509*(509+1) ∧ 509*(509+1) < q ∧ q - p < 509 :=
  ⟨259583, 259603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c510 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 510*(510+1) ∧ 510*(510+1) < q ∧ q - p < 510 :=
  ⟨260609, 260629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c511 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 511*(511+1) ∧ 511*(511+1) < q ∧ q - p < 511 :=
  ⟨261631, 261637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c512 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 512*(512+1) ∧ 512*(512+1) < q ∧ q - p < 512 :=
  ⟨262651, 262657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c513 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 513*(513+1) ∧ 513*(513+1) < q ∧ q - p < 513 :=
  ⟨263677, 263723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c514 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 514*(514+1) ∧ 514*(514+1) < q ∧ q - p < 514 :=
  ⟨264697, 264731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c515 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 515*(515+1) ∧ 515*(515+1) < q ∧ q - p < 515 :=
  ⟨265739, 265747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c516 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 516*(516+1) ∧ 516*(516+1) < q ∧ q - p < 516 :=
  ⟨266767, 266797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c517 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 517*(517+1) ∧ 517*(517+1) < q ∧ q - p < 517 :=
  ⟨267803, 267811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c518 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 518*(518+1) ∧ 518*(518+1) < q ∧ q - p < 518 :=
  ⟨268841, 268843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c519 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 519*(519+1) ∧ 519*(519+1) < q ∧ q - p < 519 :=
  ⟨269879, 269887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c520 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 520*(520+1) ∧ 520*(520+1) < q ∧ q - p < 520 :=
  ⟨270913, 270923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c521 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 521*(521+1) ∧ 521*(521+1) < q ∧ q - p < 521 :=
  ⟨271939, 271967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c522 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 522*(522+1) ∧ 522*(522+1) < q ∧ q - p < 522 :=
  ⟨273001, 273029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c523 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 523*(523+1) ∧ 523*(523+1) < q ∧ q - p < 523 :=
  ⟨274033, 274061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c524 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 524*(524+1) ∧ 524*(524+1) < q ∧ q - p < 524 :=
  ⟨275087, 275129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c525 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 525*(525+1) ∧ 525*(525+1) < q ∧ q - p < 525 :=
  ⟨276137, 276151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c526 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 526*(526+1) ∧ 526*(526+1) < q ∧ q - p < 526 :=
  ⟨277183, 277213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c527 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 527*(527+1) ∧ 527*(527+1) < q ∧ q - p < 527 :=
  ⟨278237, 278261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c528 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 528*(528+1) ∧ 528*(528+1) < q ∧ q - p < 528 :=
  ⟨279311, 279317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c529 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 529*(529+1) ∧ 529*(529+1) < q ∧ q - p < 529 :=
  ⟨280351, 280373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c530 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 530*(530+1) ∧ 530*(530+1) < q ∧ q - p < 530 :=
  ⟨281429, 281431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c531 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 531*(531+1) ∧ 531*(531+1) < q ∧ q - p < 531 :=
  ⟨282487, 282493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c532 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 532*(532+1) ∧ 532*(532+1) < q ∧ q - p < 532 :=
  ⟨283553, 283571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c533 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 533*(533+1) ∧ 533*(533+1) < q ∧ q - p < 533 :=
  ⟨284593, 284623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c534 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 534*(534+1) ∧ 534*(534+1) < q ∧ q - p < 534 :=
  ⟨285673, 285697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c535 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 535*(535+1) ∧ 535*(535+1) < q ∧ q - p < 535 :=
  ⟨286753, 286763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c536 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 536*(536+1) ∧ 536*(536+1) < q ∧ q - p < 536 :=
  ⟨287821, 287849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c537 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 537*(537+1) ∧ 537*(537+1) < q ∧ q - p < 537 :=
  ⟨288877, 288907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c538 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 538*(538+1) ∧ 538*(538+1) < q ∧ q - p < 538 :=
  ⟨289973, 289987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c539 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 539*(539+1) ∧ 539*(539+1) < q ∧ q - p < 539 :=
  ⟨291043, 291077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c540 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 540*(540+1) ∧ 540*(540+1) < q ∧ q - p < 540 :=
  ⟨292133, 292141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c541 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 541*(541+1) ∧ 541*(541+1) < q ∧ q - p < 541 :=
  ⟨293221, 293257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c542 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 542*(542+1) ∧ 542*(542+1) < q ∧ q - p < 542 :=
  ⟨294293, 294311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c543 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 543*(543+1) ∧ 543*(543+1) < q ∧ q - p < 543 :=
  ⟨295387, 295411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c544 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 544*(544+1) ∧ 544*(544+1) < q ∧ q - p < 544 :=
  ⟨296479, 296489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c545 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 545*(545+1) ∧ 545*(545+1) < q ∧ q - p < 545 :=
  ⟨297533, 297581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c546 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 546*(546+1) ∧ 546*(546+1) < q ∧ q - p < 546 :=
  ⟨298651, 298667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c547 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 547*(547+1) ∧ 547*(547+1) < q ∧ q - p < 547 :=
  ⟨299749, 299771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c548 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 548*(548+1) ∧ 548*(548+1) < q ∧ q - p < 548 :=
  ⟨300851, 300857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c549 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 549*(549+1) ∧ 549*(549+1) < q ∧ q - p < 549 :=
  ⟨301949, 301979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c550 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 550*(550+1) ∧ 550*(550+1) < q ∧ q - p < 550 :=
  ⟨303049, 303053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c551 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 551*(551+1) ∧ 551*(551+1) < q ∧ q - p < 551 :=
  ⟨304151, 304153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c552 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 552*(552+1) ∧ 552*(552+1) < q ∧ q - p < 552 :=
  ⟨305243, 305267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c553 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 553*(553+1) ∧ 553*(553+1) < q ∧ q - p < 553 :=
  ⟨306359, 306367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c554 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 554*(554+1) ∧ 554*(554+1) < q ∧ q - p < 554 :=
  ⟨307451, 307471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c555 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 555*(555+1) ∧ 555*(555+1) < q ∧ q - p < 555 :=
  ⟨308573, 308587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c556 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 556*(556+1) ∧ 556*(556+1) < q ∧ q - p < 556 :=
  ⟨309677, 309707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c557 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 557*(557+1) ∧ 557*(557+1) < q ∧ q - p < 557 :=
  ⟨310801, 310819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c558 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 558*(558+1) ∧ 558*(558+1) < q ∧ q - p < 558 :=
  ⟨311897, 311951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c559 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 559*(559+1) ∧ 559*(559+1) < q ∧ q - p < 559 :=
  ⟨313037, 313081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c560 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 560*(560+1) ∧ 560*(560+1) < q ∧ q - p < 560 :=
  ⟨314159, 314161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c561 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 561*(561+1) ∧ 561*(561+1) < q ∧ q - p < 561 :=
  ⟨315281, 315313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c562 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 562*(562+1) ∧ 562*(562+1) < q ∧ q - p < 562 :=
  ⟨316403, 316423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c563 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 563*(563+1) ∧ 563*(563+1) < q ∧ q - p < 563 :=
  ⟨317503, 317539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c564 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 564*(564+1) ∧ 564*(564+1) < q ∧ q - p < 564 :=
  ⟨318653, 318671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c565 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 565*(565+1) ∧ 565*(565+1) < q ∧ q - p < 565 :=
  ⟨319763, 319811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c566 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 566*(566+1) ∧ 566*(566+1) < q ∧ q - p < 566 :=
  ⟨320911, 320923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c567 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 567*(567+1) ∧ 567*(567+1) < q ∧ q - p < 567 :=
  ⟨322051, 322057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c568 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 568*(568+1) ∧ 568*(568+1) < q ∧ q - p < 568 :=
  ⟨323149, 323201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c569 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 569*(569+1) ∧ 569*(569+1) < q ∧ q - p < 569 :=
  ⟨324329, 324341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c570 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 570*(570+1) ∧ 570*(570+1) < q ∧ q - p < 570 :=
  ⟨325463, 325477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c571 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 571*(571+1) ∧ 571*(571+1) < q ∧ q - p < 571 :=
  ⟨326611, 326617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c572 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 572*(572+1) ∧ 572*(572+1) < q ∧ q - p < 572 :=
  ⟨327739, 327757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c573 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 573*(573+1) ∧ 573*(573+1) < q ∧ q - p < 573 :=
  ⟨328901, 328919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c574 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 574*(574+1) ∧ 574*(574+1) < q ∧ q - p < 574 :=
  ⟨330047, 330053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c575 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 575*(575+1) ∧ 575*(575+1) < q ∧ q - p < 575 :=
  ⟨331183, 331207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c576 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 576*(576+1) ∧ 576*(576+1) < q ∧ q - p < 576 :=
  ⟨332317, 332393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c577 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 577*(577+1) ∧ 577*(577+1) < q ∧ q - p < 577 :=
  ⟨333503, 333517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c578 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 578*(578+1) ∧ 578*(578+1) < q ∧ q - p < 578 :=
  ⟨334661, 334667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c579 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 579*(579+1) ∧ 579*(579+1) < q ∧ q - p < 579 :=
  ⟨335813, 335821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c580 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 580*(580+1) ∧ 580*(580+1) < q ∧ q - p < 580 :=
  ⟨336977, 336983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c581 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 581*(581+1) ∧ 581*(581+1) < q ∧ q - p < 581 :=
  ⟨338141, 338153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c582 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 582*(582+1) ∧ 582*(582+1) < q ∧ q - p < 582 :=
  ⟨339289, 339307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c583 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 583*(583+1) ∧ 583*(583+1) < q ∧ q - p < 583 :=
  ⟨340453, 340477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c584 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 584*(584+1) ∧ 584*(584+1) < q ∧ q - p < 584 :=
  ⟨341629, 341641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c585 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 585*(585+1) ∧ 585*(585+1) < q ∧ q - p < 585 :=
  ⟨342803, 342821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c586 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 586*(586+1) ∧ 586*(586+1) < q ∧ q - p < 586 :=
  ⟨343963, 343997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c587 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 587*(587+1) ∧ 587*(587+1) < q ∧ q - p < 587 :=
  ⟨345143, 345181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c588 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 588*(588+1) ∧ 588*(588+1) < q ∧ q - p < 588 :=
  ⟨346331, 346337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c589 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 589*(589+1) ∧ 589*(589+1) < q ∧ q - p < 589 :=
  ⟨347509, 347513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c590 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 590*(590+1) ∧ 590*(590+1) < q ∧ q - p < 590 :=
  ⟨348671, 348709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c591 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 591*(591+1) ∧ 591*(591+1) < q ∧ q - p < 591 :=
  ⟨349871, 349903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c592 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 592*(592+1) ∧ 592*(592+1) < q ∧ q - p < 592 :=
  ⟨351053, 351059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c593 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 593*(593+1) ∧ 593*(593+1) < q ∧ q - p < 593 :=
  ⟨352237, 352249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c594 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 594*(594+1) ∧ 594*(594+1) < q ∧ q - p < 594 :=
  ⟨353429, 353443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c595 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 595*(595+1) ∧ 595*(595+1) < q ∧ q - p < 595 :=
  ⟨354619, 354643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c596 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 596*(596+1) ∧ 596*(596+1) < q ∧ q - p < 596 :=
  ⟨355811, 355819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c597 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 597*(597+1) ∧ 597*(597+1) < q ∧ q - p < 597 :=
  ⟨356999, 357031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c598 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 598*(598+1) ∧ 598*(598+1) < q ∧ q - p < 598 :=
  ⟨358201, 358213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c599 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 599*(599+1) ∧ 599*(599+1) < q ∧ q - p < 599 :=
  ⟨359389, 359407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c600 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 600*(600+1) ∧ 600*(600+1) < q ∧ q - p < 600 :=
  ⟨360593, 360611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c601 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 601*(601+1) ∧ 601*(601+1) < q ∧ q - p < 601 :=
  ⟨361799, 361807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c602 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 602*(602+1) ∧ 602*(602+1) < q ∧ q - p < 602 :=
  ⟨362987, 363017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c603 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 603*(603+1) ∧ 603*(603+1) < q ∧ q - p < 603 :=
  ⟨364193, 364213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c604 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 604*(604+1) ∧ 604*(604+1) < q ∧ q - p < 604 :=
  ⟨365419, 365423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c605 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 605*(605+1) ∧ 605*(605+1) < q ∧ q - p < 605 :=
  ⟨366607, 366631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c606 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 606*(606+1) ∧ 606*(606+1) < q ∧ q - p < 606 :=
  ⟨367841, 367849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c607 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 607*(607+1) ∧ 607*(607+1) < q ∧ q - p < 607 :=
  ⟨369029, 369067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c608 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 608*(608+1) ∧ 608*(608+1) < q ∧ q - p < 608 :=
  ⟨370261, 370373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c609 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 609*(609+1) ∧ 609*(609+1) < q ∧ q - p < 609 :=
  ⟨371479, 371491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c610 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 610*(610+1) ∧ 610*(610+1) < q ∧ q - p < 610 :=
  ⟨372709, 372719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c611 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 611*(611+1) ∧ 611*(611+1) < q ∧ q - p < 611 :=
  ⟨373909, 373937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c612 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 612*(612+1) ∧ 612*(612+1) < q ∧ q - p < 612 :=
  ⟨375149, 375157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c613 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 613*(613+1) ∧ 613*(613+1) < q ∧ q - p < 613 :=
  ⟨376373, 376393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c614 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 614*(614+1) ∧ 614*(614+1) < q ∧ q - p < 614 :=
  ⟨377599, 377617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c615 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 615*(615+1) ∧ 615*(615+1) < q ∧ q - p < 615 :=
  ⟨378823, 378869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c616 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 616*(616+1) ∧ 616*(616+1) < q ∧ q - p < 616 :=
  ⟨380071, 380117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c617 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 617*(617+1) ∧ 617*(617+1) < q ∧ q - p < 617 :=
  ⟨381301, 381319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c618 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 618*(618+1) ∧ 618*(618+1) < q ∧ q - p < 618 :=
  ⟨382541, 382549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c619 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 619*(619+1) ∧ 619*(619+1) < q ∧ q - p < 619 :=
  ⟨383777, 383791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c620 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 620*(620+1) ∧ 620*(620+1) < q ∧ q - p < 620 :=
  ⟨385013, 385027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c621 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 621*(621+1) ∧ 621*(621+1) < q ∧ q - p < 621 :=
  ⟨386249, 386263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c622 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 622*(622+1) ∧ 622*(622+1) < q ∧ q - p < 622 :=
  ⟨387503, 387509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c623 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 623*(623+1) ∧ 623*(623+1) < q ∧ q - p < 623 :=
  ⟨388727, 388757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c624 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 624*(624+1) ∧ 624*(624+1) < q ∧ q - p < 624 :=
  ⟨389999, 390001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c625 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 625*(625+1) ∧ 625*(625+1) < q ∧ q - p < 625 :=
  ⟨391249, 391273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c626 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 626*(626+1) ∧ 626*(626+1) < q ∧ q - p < 626 :=
  ⟨392489, 392503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c627 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 627*(627+1) ∧ 627*(627+1) < q ∧ q - p < 627 :=
  ⟨393749, 393761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c628 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 628*(628+1) ∧ 628*(628+1) < q ∧ q - p < 628 :=
  ⟨394993, 395023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c629 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 629*(629+1) ∧ 629*(629+1) < q ∧ q - p < 629 :=
  ⟨396269, 396293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c630 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 630*(630+1) ∧ 630*(630+1) < q ∧ q - p < 630 :=
  ⟨397519, 397541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c631 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 631*(631+1) ∧ 631*(631+1) < q ∧ q - p < 631 :=
  ⟨398771, 398813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c632 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 632*(632+1) ∧ 632*(632+1) < q ∧ q - p < 632 :=
  ⟨400051, 400067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c633 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 633*(633+1) ∧ 633*(633+1) < q ∧ q - p < 633 :=
  ⟨401321, 401329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c634 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 634*(634+1) ∧ 634*(634+1) < q ∧ q - p < 634 :=
  ⟨402587, 402593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c635 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 635*(635+1) ∧ 635*(635+1) < q ∧ q - p < 635 :=
  ⟨403849, 403861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c636 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 636*(636+1) ∧ 636*(636+1) < q ∧ q - p < 636 :=
  ⟨405091, 405143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c637 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 637*(637+1) ∧ 637*(637+1) < q ∧ q - p < 637 :=
  ⟨406403, 406423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c638 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 638*(638+1) ∧ 638*(638+1) < q ∧ q - p < 638 :=
  ⟨407669, 407699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c639 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 639*(639+1) ∧ 639*(639+1) < q ∧ q - p < 639 :=
  ⟨408959, 408971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c640 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 640*(640+1) ∧ 640*(640+1) < q ∧ q - p < 640 :=
  ⟨410239, 410243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c641 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 641*(641+1) ∧ 641*(641+1) < q ∧ q - p < 641 :=
  ⟨411503, 411527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c642 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 642*(642+1) ∧ 642*(642+1) < q ∧ q - p < 642 :=
  ⟨412793, 412807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c643 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 643*(643+1) ∧ 643*(643+1) < q ∧ q - p < 643 :=
  ⟨414083, 414097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c644 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 644*(644+1) ∧ 644*(644+1) < q ∧ q - p < 644 :=
  ⟨415379, 415381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c645 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 645*(645+1) ∧ 645*(645+1) < q ∧ q - p < 645 :=
  ⟨416659, 416677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c646 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 646*(646+1) ∧ 646*(646+1) < q ∧ q - p < 646 :=
  ⟨417961, 417983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c647 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 647*(647+1) ∧ 647*(647+1) < q ∧ q - p < 647 :=
  ⟨419249, 419261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c648 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 648*(648+1) ∧ 648*(648+1) < q ∧ q - p < 648 :=
  ⟨420551, 420557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c649 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 649*(649+1) ∧ 649*(649+1) < q ∧ q - p < 649 :=
  ⟨421847, 421891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c650 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 650*(650+1) ∧ 650*(650+1) < q ∧ q - p < 650 :=
  ⟨423133, 423173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c651 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 651*(651+1) ∧ 651*(651+1) < q ∧ q - p < 651 :=
  ⟨424451, 424471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c652 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 652*(652+1) ∧ 652*(652+1) < q ∧ q - p < 652 :=
  ⟨425713, 425779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c653 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 653*(653+1) ∧ 653*(653+1) < q ∧ q - p < 653 :=
  ⟨427043, 427067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c654 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 654*(654+1) ∧ 654*(654+1) < q ∧ q - p < 654 :=
  ⟨428369, 428401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c655 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 655*(655+1) ∧ 655*(655+1) < q ∧ q - p < 655 :=
  ⟨429679, 429683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c656 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 656*(656+1) ∧ 656*(656+1) < q ∧ q - p < 656 :=
  ⟨430987, 430999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c657 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 657*(657+1) ∧ 657*(657+1) < q ∧ q - p < 657 :=
  ⟨432301, 432317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c658 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 658*(658+1) ∧ 658*(658+1) < q ∧ q - p < 658 :=
  ⟨433607, 433627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c659 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 659*(659+1) ∧ 659*(659+1) < q ∧ q - p < 659 :=
  ⟨434939, 434947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c660 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 660*(660+1) ∧ 660*(660+1) < q ∧ q - p < 660 :=
  ⟨436253, 436273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c661 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 661*(661+1) ∧ 661*(661+1) < q ∧ q - p < 661 :=
  ⟨437557, 437587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c662 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 662*(662+1) ∧ 662*(662+1) < q ∧ q - p < 662 :=
  ⟨438899, 438913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c663 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 663*(663+1) ∧ 663*(663+1) < q ∧ q - p < 663 :=
  ⟨440227, 440239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c664 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 664*(664+1) ∧ 664*(664+1) < q ∧ q - p < 664 :=
  ⟨441557, 441563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c665 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 665*(665+1) ∧ 665*(665+1) < q ∧ q - p < 665 :=
  ⟨442879, 442903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c666 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 666*(666+1) ∧ 666*(666+1) < q ∧ q - p < 666 :=
  ⟨444209, 444253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c667 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 667*(667+1) ∧ 667*(667+1) < q ∧ q - p < 667 :=
  ⟨445541, 445567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c668 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 668*(668+1) ∧ 668*(668+1) < q ∧ q - p < 668 :=
  ⟨446891, 446893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c669 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 669*(669+1) ∧ 669*(669+1) < q ∧ q - p < 669 :=
  ⟨448207, 448241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c670 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 670*(670+1) ∧ 670*(670+1) < q ∧ q - p < 670 :=
  ⟨449569, 449591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c671 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 671*(671+1) ∧ 671*(671+1) < q ∧ q - p < 671 :=
  ⟨450899, 450913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c672 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 672*(672+1) ∧ 672*(672+1) < q ∧ q - p < 672 :=
  ⟨452239, 452269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c673 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 673*(673+1) ∧ 673*(673+1) < q ∧ q - p < 673 :=
  ⟨453601, 453617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c674 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 674*(674+1) ∧ 674*(674+1) < q ∧ q - p < 674 :=
  ⟨454943, 454967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c675 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 675*(675+1) ∧ 675*(675+1) < q ∧ q - p < 675 :=
  ⟨456293, 456329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c676 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 676*(676+1) ∧ 676*(676+1) < q ∧ q - p < 676 :=
  ⟨457651, 457661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c677 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 677*(677+1) ∧ 677*(677+1) < q ∧ q - p < 677 :=
  ⟨458993, 459007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c678 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 678*(678+1) ∧ 678*(678+1) < q ∧ q - p < 678 :=
  ⟨460349, 460373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c679 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 679*(679+1) ∧ 679*(679+1) < q ∧ q - p < 679 :=
  ⟨461717, 461801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c680 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 680*(680+1) ∧ 680*(680+1) < q ∧ q - p < 680 :=
  ⟨463033, 463093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c681 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 681*(681+1) ∧ 681*(681+1) < q ∧ q - p < 681 :=
  ⟨464437, 464447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c682 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 682*(682+1) ∧ 682*(682+1) < q ∧ q - p < 682 :=
  ⟨465799, 465809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c683 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 683*(683+1) ∧ 683*(683+1) < q ∧ q - p < 683 :=
  ⟨467171, 467183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c684 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 684*(684+1) ∧ 684*(684+1) < q ∧ q - p < 684 :=
  ⟨468527, 468551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c685 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 685*(685+1) ∧ 685*(685+1) < q ∧ q - p < 685 :=
  ⟨469907, 469919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c686 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 686*(686+1) ∧ 686*(686+1) < q ∧ q - p < 686 :=
  ⟨471281, 471283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c687 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 687*(687+1) ∧ 687*(687+1) < q ∧ q - p < 687 :=
  ⟨472643, 472669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c688 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 688*(688+1) ∧ 688*(688+1) < q ∧ q - p < 688 :=
  ⟨474029, 474037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c689 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 689*(689+1) ∧ 689*(689+1) < q ∧ q - p < 689 :=
  ⟨475403, 475417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c690 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 690*(690+1) ∧ 690*(690+1) < q ∧ q - p < 690 :=
  ⟨476783, 476803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c691 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 691*(691+1) ∧ 691*(691+1) < q ∧ q - p < 691 :=
  ⟨478171, 478189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c692 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 692*(692+1) ∧ 692*(692+1) < q ∧ q - p < 692 :=
  ⟨479543, 479561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c693 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 693*(693+1) ∧ 693*(693+1) < q ∧ q - p < 693 :=
  ⟨480941, 480959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c694 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 694*(694+1) ∧ 694*(694+1) < q ∧ q - p < 694 :=
  ⟨482323, 482347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c695 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 695*(695+1) ∧ 695*(695+1) < q ∧ q - p < 695 :=
  ⟨483719, 483727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c696 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 696*(696+1) ∧ 696*(696+1) < q ∧ q - p < 696 :=
  ⟨485101, 485113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c697 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 697*(697+1) ∧ 697*(697+1) < q ∧ q - p < 697 :=
  ⟨486503, 486509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c698 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 698*(698+1) ∧ 698*(698+1) < q ∧ q - p < 698 :=
  ⟨487897, 487933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c699 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 699*(699+1) ∧ 699*(699+1) < q ∧ q - p < 699 :=
  ⟨489299, 489329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c700 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 700*(700+1) ∧ 700*(700+1) < q ∧ q - p < 700 :=
  ⟨490697, 490733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c701 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 701*(701+1) ∧ 701*(701+1) < q ∧ q - p < 701 :=
  ⟨492083, 492103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c702 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 702*(702+1) ∧ 702*(702+1) < q ∧ q - p < 702 :=
  ⟨493481, 493523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c703 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 703*(703+1) ∧ 703*(703+1) < q ∧ q - p < 703 :=
  ⟨494903, 494917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c704 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 704*(704+1) ∧ 704*(704+1) < q ∧ q - p < 704 :=
  ⟨496313, 496333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c705 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 705*(705+1) ∧ 705*(705+1) < q ∧ q - p < 705 :=
  ⟨497729, 497737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c706 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 706*(706+1) ∧ 706*(706+1) < q ∧ q - p < 706 :=
  ⟨499141, 499151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c707 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 707*(707+1) ∧ 707*(707+1) < q ∧ q - p < 707 :=
  ⟨500527, 500567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c708 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 708*(708+1) ∧ 708*(708+1) < q ∧ q - p < 708 :=
  ⟨501971, 501997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c709 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 709*(709+1) ∧ 709*(709+1) < q ∧ q - p < 709 :=
  ⟨503389, 503407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c710 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 710*(710+1) ∧ 710*(710+1) < q ∧ q - p < 710 :=
  ⟨504799, 504817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c711 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 711*(711+1) ∧ 711*(711+1) < q ∧ q - p < 711 :=
  ⟨506213, 506251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c712 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 712*(712+1) ∧ 712*(712+1) < q ∧ q - p < 712 :=
  ⟨507641, 507667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c713 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 713*(713+1) ∧ 713*(713+1) < q ∧ q - p < 713 :=
  ⟨509071, 509087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c714 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 714*(714+1) ∧ 714*(714+1) < q ∧ q - p < 714 :=
  ⟨510481, 510529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c715 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 715*(715+1) ∧ 715*(715+1) < q ∧ q - p < 715 :=
  ⟨511939, 511961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c716 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 716*(716+1) ∧ 716*(716+1) < q ∧ q - p < 716 :=
  ⟨513371, 513397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c717 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 717*(717+1) ∧ 717*(717+1) < q ∧ q - p < 717 :=
  ⟨514793, 514819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c718 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 718*(718+1) ∧ 718*(718+1) < q ∧ q - p < 718 :=
  ⟨516233, 516247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c719 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 719*(719+1) ∧ 719*(719+1) < q ∧ q - p < 719 :=
  ⟨517639, 517711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c720 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 720*(720+1) ∧ 720*(720+1) < q ∧ q - p < 720 :=
  ⟨519119, 519121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c721 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 721*(721+1) ∧ 721*(721+1) < q ∧ q - p < 721 :=
  ⟨520549, 520567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c722 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 722*(722+1) ∧ 722*(722+1) < q ∧ q - p < 722 :=
  ⟨521999, 522017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c723 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 723*(723+1) ∧ 723*(723+1) < q ∧ q - p < 723 :=
  ⟨523433, 523459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c724 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 724*(724+1) ∧ 724*(724+1) < q ∧ q - p < 724 :=
  ⟨524899, 524921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c725 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 725*(725+1) ∧ 725*(725+1) < q ∧ q - p < 725 :=
  ⟨526307, 526367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c726 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 726*(726+1) ∧ 726*(726+1) < q ∧ q - p < 726 :=
  ⟨527789, 527803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c727 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 727*(727+1) ∧ 727*(727+1) < q ∧ q - p < 727 :=
  ⟨529241, 529259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c728 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 728*(728+1) ∧ 728*(728+1) < q ∧ q - p < 728 :=
  ⟨530711, 530713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c729 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 729*(729+1) ∧ 729*(729+1) < q ∧ q - p < 729 :=
  ⟨532163, 532183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c730 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 730*(730+1) ∧ 730*(730+1) < q ∧ q - p < 730 :=
  ⟨533593, 533633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c731 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 731*(731+1) ∧ 731*(731+1) < q ∧ q - p < 731 :=
  ⟨535061, 535099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c732 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 732*(732+1) ∧ 732*(732+1) < q ∧ q - p < 732 :=
  ⟨536533, 536561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c733 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 733*(733+1) ∧ 733*(733+1) < q ∧ q - p < 733 :=
  ⟨538019, 538049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c734 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 734*(734+1) ∧ 734*(734+1) < q ∧ q - p < 734 :=
  ⟨539479, 539501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c735 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 735*(735+1) ∧ 735*(735+1) < q ∧ q - p < 735 :=
  ⟨540907, 540961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c736 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 736*(736+1) ∧ 736*(736+1) < q ∧ q - p < 736 :=
  ⟨542401, 542441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c737 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 737*(737+1) ∧ 737*(737+1) < q ∧ q - p < 737 :=
  ⟨543901, 543911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c738 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 738*(738+1) ∧ 738*(738+1) < q ∧ q - p < 738 :=
  ⟨545371, 545387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c739 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 739*(739+1) ∧ 739*(739+1) < q ∧ q - p < 739 :=
  ⟨546859, 546863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c740 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 740*(740+1) ∧ 740*(740+1) < q ∧ q - p < 740 :=
  ⟨548323, 548347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c741 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 741*(741+1) ∧ 741*(741+1) < q ∧ q - p < 741 :=
  ⟨549817, 549833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c742 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 742*(742+1) ∧ 742*(742+1) < q ∧ q - p < 742 :=
  ⟨551297, 551311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c743 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 743*(743+1) ∧ 743*(743+1) < q ∧ q - p < 743 :=
  ⟨552791, 552793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c744 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 744*(744+1) ∧ 744*(744+1) < q ∧ q - p < 744 :=
  ⟨554269, 554293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c745 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 745*(745+1) ∧ 745*(745+1) < q ∧ q - p < 745 :=
  ⟨555767, 555823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c746 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 746*(746+1) ∧ 746*(746+1) < q ∧ q - p < 746 :=
  ⟨557261, 557269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c747 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 747*(747+1) ∧ 747*(747+1) < q ∧ q - p < 747 :=
  ⟨558731, 558757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c748 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 748*(748+1) ∧ 748*(748+1) < q ∧ q - p < 748 :=
  ⟨560249, 560281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c749 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 749*(749+1) ∧ 749*(749+1) < q ∧ q - p < 749 :=
  ⟨561733, 561761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c750 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 750*(750+1) ∧ 750*(750+1) < q ∧ q - p < 750 :=
  ⟨563249, 563263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c751 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 751*(751+1) ∧ 751*(751+1) < q ∧ q - p < 751 :=
  ⟨564713, 564761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c752 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 752*(752+1) ∧ 752*(752+1) < q ∧ q - p < 752 :=
  ⟨566233, 566273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c753 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 753*(753+1) ∧ 753*(753+1) < q ∧ q - p < 753 :=
  ⟨567761, 567767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c754 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 754*(754+1) ∧ 754*(754+1) < q ∧ q - p < 754 :=
  ⟨569269, 569321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c755 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 755*(755+1) ∧ 755*(755+1) < q ∧ q - p < 755 :=
  ⟨570743, 570781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c756 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 756*(756+1) ∧ 756*(756+1) < q ∧ q - p < 756 :=
  ⟨572281, 572303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c757 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 757*(757+1) ∧ 757*(757+1) < q ∧ q - p < 757 :=
  ⟨573791, 573809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c758 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 758*(758+1) ∧ 758*(758+1) < q ∧ q - p < 758 :=
  ⟨575317, 575359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c759 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 759*(759+1) ∧ 759*(759+1) < q ∧ q - p < 759 :=
  ⟨576791, 576881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c760 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 760*(760+1) ∧ 760*(760+1) < q ∧ q - p < 760 :=
  ⟨578353, 578363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c761 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 761*(761+1) ∧ 761*(761+1) < q ∧ q - p < 761 :=
  ⟨579881, 579883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c762 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 762*(762+1) ∧ 762*(762+1) < q ∧ q - p < 762 :=
  ⟨581393, 581407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c763 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 763*(763+1) ∧ 763*(763+1) < q ∧ q - p < 763 :=
  ⟨582931, 582937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c764 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 764*(764+1) ∧ 764*(764+1) < q ∧ q - p < 764 :=
  ⟨584447, 584471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c765 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 765*(765+1) ∧ 765*(765+1) < q ∧ q - p < 765 :=
  ⟨585989, 585997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c766 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 766*(766+1) ∧ 766*(766+1) < q ∧ q - p < 766 :=
  ⟨587519, 587527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c767 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 767*(767+1) ∧ 767*(767+1) < q ∧ q - p < 767 :=
  ⟨589049, 589063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c768 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 768*(768+1) ∧ 768*(768+1) < q ∧ q - p < 768 :=
  ⟨590573, 590593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c769 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 769*(769+1) ∧ 769*(769+1) < q ∧ q - p < 769 :=
  ⟨592129, 592133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c770 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 770*(770+1) ∧ 770*(770+1) < q ∧ q - p < 770 :=
  ⟨593651, 593689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c771 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 771*(771+1) ∧ 771*(771+1) < q ∧ q - p < 771 :=
  ⟨595207, 595229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c772 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 772*(772+1) ∧ 772*(772+1) < q ∧ q - p < 772 :=
  ⟨596749, 596767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c773 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 773*(773+1) ∧ 773*(773+1) < q ∧ q - p < 773 :=
  ⟨598261, 598303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c774 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 774*(774+1) ∧ 774*(774+1) < q ∧ q - p < 774 :=
  ⟨599843, 599857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c775 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 775*(775+1) ∧ 775*(775+1) < q ∧ q - p < 775 :=
  ⟨601397, 601411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c776 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 776*(776+1) ∧ 776*(776+1) < q ∧ q - p < 776 :=
  ⟨602951, 602971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c777 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 777*(777+1) ∧ 777*(777+1) < q ∧ q - p < 777 :=
  ⟨604481, 604517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c778 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 778*(778+1) ∧ 778*(778+1) < q ∧ q - p < 778 :=
  ⟨606059, 606077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c779 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 779*(779+1) ∧ 779*(779+1) < q ∧ q - p < 779 :=
  ⟨607619, 607627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c780 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 780*(780+1) ∧ 780*(780+1) < q ∧ q - p < 780 :=
  ⟨609179, 609199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c781 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 781*(781+1) ∧ 781*(781+1) < q ∧ q - p < 781 :=
  ⟨610741, 610763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c782 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 782*(782+1) ∧ 782*(782+1) < q ∧ q - p < 782 :=
  ⟨612301, 612307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c783 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 783*(783+1) ∧ 783*(783+1) < q ∧ q - p < 783 :=
  ⟨613861, 613883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c784 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 784*(784+1) ∧ 784*(784+1) < q ∧ q - p < 784 :=
  ⟨615437, 615449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c785 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 785*(785+1) ∧ 785*(785+1) < q ∧ q - p < 785 :=
  ⟨616999, 617011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c786 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 786*(786+1) ∧ 786*(786+1) < q ∧ q - p < 786 :=
  ⟨618581, 618587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c787 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 787*(787+1) ∧ 787*(787+1) < q ∧ q - p < 787 :=
  ⟨620117, 620159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c788 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 788*(788+1) ∧ 788*(788+1) < q ∧ q - p < 788 :=
  ⟨621721, 621739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c789 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 789*(789+1) ∧ 789*(789+1) < q ∧ q - p < 789 :=
  ⟨623303, 623321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c790 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 790*(790+1) ∧ 790*(790+1) < q ∧ q - p < 790 :=
  ⟨624859, 624917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c791 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 791*(791+1) ∧ 791*(791+1) < q ∧ q - p < 791 :=
  ⟨626443, 626477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c792 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 792*(792+1) ∧ 792*(792+1) < q ∧ q - p < 792 :=
  ⟨628051, 628057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c793 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 793*(793+1) ∧ 793*(793+1) < q ∧ q - p < 793 :=
  ⟨629623, 629653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c794 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 794*(794+1) ∧ 794*(794+1) < q ∧ q - p < 794 :=
  ⟨631229, 631247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c795 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 795*(795+1) ∧ 795*(795+1) < q ∧ q - p < 795 :=
  ⟨632813, 632839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c796 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 796*(796+1) ∧ 796*(796+1) < q ∧ q - p < 796 :=
  ⟨634397, 634421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c797 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 797*(797+1) ∧ 797*(797+1) < q ∧ q - p < 797 :=
  ⟨635989, 636017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c798 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 798*(798+1) ∧ 798*(798+1) < q ∧ q - p < 798 :=
  ⟨637601, 637603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c799 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 799*(799+1) ∧ 799*(799+1) < q ∧ q - p < 799 :=
  ⟨639181, 639211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c800 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 800*(800+1) ∧ 800*(800+1) < q ∧ q - p < 800 :=
  ⟨640793, 640837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c801 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 801*(801+1) ∧ 801*(801+1) < q ∧ q - p < 801 :=
  ⟨642373, 642403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c802 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 802*(802+1) ∧ 802*(802+1) < q ∧ q - p < 802 :=
  ⟨643991, 644009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c803 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 803*(803+1) ∧ 803*(803+1) < q ∧ q - p < 803 :=
  ⟨645611, 645629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c804 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 804*(804+1) ∧ 804*(804+1) < q ∧ q - p < 804 :=
  ⟨647219, 647261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c805 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 805*(805+1) ∧ 805*(805+1) < q ∧ q - p < 805 :=
  ⟨648803, 648841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c806 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 806*(806+1) ∧ 806*(806+1) < q ∧ q - p < 806 :=
  ⟨650413, 650449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c807 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 807*(807+1) ∧ 807*(807+1) < q ∧ q - p < 807 :=
  ⟨652039, 652063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c808 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 808*(808+1) ∧ 808*(808+1) < q ∧ q - p < 808 :=
  ⟨653659, 653687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c809 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 809*(809+1) ∧ 809*(809+1) < q ∧ q - p < 809 :=
  ⟨655289, 655301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c810 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 810*(810+1) ∧ 810*(810+1) < q ∧ q - p < 810 :=
  ⟨656891, 656917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c811 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 811*(811+1) ∧ 811*(811+1) < q ∧ q - p < 811 :=
  ⟨658507, 658547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c812 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 812*(812+1) ∧ 812*(812+1) < q ∧ q - p < 812 :=
  ⟨660137, 660157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c813 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 813*(813+1) ∧ 813*(813+1) < q ∧ q - p < 813 :=
  ⟨661777, 661823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c814 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 814*(814+1) ∧ 814*(814+1) < q ∧ q - p < 814 :=
  ⟨663409, 663437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c815 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 815*(815+1) ∧ 815*(815+1) < q ∧ q - p < 815 :=
  ⟨665039, 665047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c816 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 816*(816+1) ∧ 816*(816+1) < q ∧ q - p < 816 :=
  ⟨666671, 666683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c817 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 817*(817+1) ∧ 817*(817+1) < q ∧ q - p < 817 :=
  ⟨668303, 668347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c818 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 818*(818+1) ∧ 818*(818+1) < q ∧ q - p < 818 :=
  ⟨669937, 669943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c819 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 819*(819+1) ∧ 819*(819+1) < q ∧ q - p < 819 :=
  ⟨671557, 671581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c820 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 820*(820+1) ∧ 820*(820+1) < q ∧ q - p < 820 :=
  ⟨673207, 673223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c821 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 821*(821+1) ∧ 821*(821+1) < q ∧ q - p < 821 :=
  ⟨674857, 674867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c822 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 822*(822+1) ∧ 822*(822+1) < q ∧ q - p < 822 :=
  ⟨676493, 676523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c823 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 823*(823+1) ∧ 823*(823+1) < q ∧ q - p < 823 :=
  ⟨678133, 678157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c824 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 824*(824+1) ∧ 824*(824+1) < q ∧ q - p < 824 :=
  ⟨679793, 679807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c825 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 825*(825+1) ∧ 825*(825+1) < q ∧ q - p < 825 :=
  ⟨681449, 681451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c826 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 826*(826+1) ∧ 826*(826+1) < q ∧ q - p < 826 :=
  ⟨683087, 683119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c827 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 827*(827+1) ∧ 827*(827+1) < q ∧ q - p < 827 :=
  ⟨684751, 684757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c828 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 828*(828+1) ∧ 828*(828+1) < q ∧ q - p < 828 :=
  ⟨686363, 686417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c829 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 829*(829+1) ∧ 829*(829+1) < q ∧ q - p < 829 :=
  ⟨688067, 688073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c830 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 830*(830+1) ∧ 830*(830+1) < q ∧ q - p < 830 :=
  ⟨689723, 689761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c831 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 831*(831+1) ∧ 831*(831+1) < q ∧ q - p < 831 :=
  ⟨691381, 691399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c832 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 832*(832+1) ∧ 832*(832+1) < q ∧ q - p < 832 :=
  ⟨693041, 693061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c833 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 833*(833+1) ∧ 833*(833+1) < q ∧ q - p < 833 :=
  ⟨694721, 694747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c834 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 834*(834+1) ∧ 834*(834+1) < q ∧ q - p < 834 :=
  ⟨696379, 696403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c835 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 835*(835+1) ∧ 835*(835+1) < q ∧ q - p < 835 :=
  ⟨698053, 698077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c836 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 836*(836+1) ∧ 836*(836+1) < q ∧ q - p < 836 :=
  ⟨699719, 699733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c837 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 837*(837+1) ∧ 837*(837+1) < q ∧ q - p < 837 :=
  ⟨701401, 701413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c838 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 838*(838+1) ∧ 838*(838+1) < q ∧ q - p < 838 :=
  ⟨703081, 703117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c839 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 839*(839+1) ∧ 839*(839+1) < q ∧ q - p < 839 :=
  ⟨704747, 704761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c840 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 840*(840+1) ∧ 840*(840+1) < q ∧ q - p < 840 :=
  ⟨706427, 706463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c841 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 841*(841+1) ∧ 841*(841+1) < q ∧ q - p < 841 :=
  ⟨708119, 708131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c842 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 842*(842+1) ∧ 842*(842+1) < q ∧ q - p < 842 :=
  ⟨709799, 709817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c843 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 843*(843+1) ∧ 843*(843+1) < q ∧ q - p < 843 :=
  ⟨711479, 711497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c844 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 844*(844+1) ∧ 844*(844+1) < q ∧ q - p < 844 :=
  ⟨713177, 713183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c845 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 845*(845+1) ∧ 845*(845+1) < q ∧ q - p < 845 :=
  ⟨714869, 714881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c846 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 846*(846+1) ∧ 846*(846+1) < q ∧ q - p < 846 :=
  ⟨716549, 716563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c847 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 847*(847+1) ∧ 847*(847+1) < q ∧ q - p < 847 :=
  ⟨718241, 718259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c848 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 848*(848+1) ∧ 848*(848+1) < q ∧ q - p < 848 :=
  ⟨719951, 719959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c849 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 849*(849+1) ∧ 849*(849+1) < q ∧ q - p < 849 :=
  ⟨721631, 721661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c850 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 850*(850+1) ∧ 850*(850+1) < q ∧ q - p < 850 :=
  ⟨723337, 723353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c851 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 851*(851+1) ∧ 851*(851+1) < q ∧ q - p < 851 :=
  ⟨725041, 725057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c852 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 852*(852+1) ∧ 852*(852+1) < q ∧ q - p < 852 :=
  ⟨726751, 726779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c853 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 853*(853+1) ∧ 853*(853+1) < q ∧ q - p < 853 :=
  ⟨728437, 728471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c854 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 854*(854+1) ∧ 854*(854+1) < q ∧ q - p < 854 :=
  ⟨730157, 730187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c855 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 855*(855+1) ∧ 855*(855+1) < q ∧ q - p < 855 :=
  ⟨731869, 731881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c856 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 856*(856+1) ∧ 856*(856+1) < q ∧ q - p < 856 :=
  ⟨733591, 733619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c857 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 857*(857+1) ∧ 857*(857+1) < q ∧ q - p < 857 :=
  ⟨735283, 735307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c858 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 858*(858+1) ∧ 858*(858+1) < q ∧ q - p < 858 :=
  ⟨737017, 737039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c859 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 859*(859+1) ∧ 859*(859+1) < q ∧ q - p < 859 :=
  ⟨738721, 738743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c860 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 860*(860+1) ∧ 860*(860+1) < q ∧ q - p < 860 :=
  ⟨740429, 740461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c861 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 861*(861+1) ∧ 861*(861+1) < q ∧ q - p < 861 :=
  ⟨742153, 742193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c862 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 862*(862+1) ∧ 862*(862+1) < q ∧ q - p < 862 :=
  ⟨743891, 743917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c863 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 863*(863+1) ∧ 863*(863+1) < q ∧ q - p < 863 :=
  ⟨745631, 745649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c864 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 864*(864+1) ∧ 864*(864+1) < q ∧ q - p < 864 :=
  ⟨747343, 747361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c865 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 865*(865+1) ∧ 865*(865+1) < q ∧ q - p < 865 :=
  ⟨749083, 749093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c866 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 866*(866+1) ∧ 866*(866+1) < q ∧ q - p < 866 :=
  ⟨750817, 750829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c867 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 867*(867+1) ∧ 867*(867+1) < q ∧ q - p < 867 :=
  ⟨752527, 752569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c868 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 868*(868+1) ∧ 868*(868+1) < q ∧ q - p < 868 :=
  ⟨754289, 754297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c869 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 869*(869+1) ∧ 869*(869+1) < q ∧ q - p < 869 :=
  ⟨756023, 756043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c870 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 870*(870+1) ∧ 870*(870+1) < q ∧ q - p < 870 :=
  ⟨757763, 757793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c871 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 871*(871+1) ∧ 871*(871+1) < q ∧ q - p < 871 :=
  ⟨759503, 759523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c872 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 872*(872+1) ∧ 872*(872+1) < q ∧ q - p < 872 :=
  ⟨761251, 761261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c873 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 873*(873+1) ∧ 873*(873+1) < q ∧ q - p < 873 :=
  ⟨763001, 763013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c874 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 874*(874+1) ∧ 874*(874+1) < q ∧ q - p < 874 :=
  ⟨764723, 764783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c875 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 875*(875+1) ∧ 875*(875+1) < q ∧ q - p < 875 :=
  ⟨766487, 766501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c876 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 876*(876+1) ∧ 876*(876+1) < q ∧ q - p < 876 :=
  ⟨768241, 768259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c877 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 877*(877+1) ∧ 877*(877+1) < q ∧ q - p < 877 :=
  ⟨769999, 770027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c878 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 878*(878+1) ∧ 878*(878+1) < q ∧ q - p < 878 :=
  ⟨771739, 771763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c879 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 879*(879+1) ∧ 879*(879+1) < q ∧ q - p < 879 :=
  ⟨773501, 773533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c880 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 880*(880+1) ∧ 880*(880+1) < q ∧ q - p < 880 :=
  ⟨775273, 775309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c881 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 881*(881+1) ∧ 881*(881+1) < q ∧ q - p < 881 :=
  ⟨777041, 777071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c882 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 882*(882+1) ∧ 882*(882+1) < q ∧ q - p < 882 :=
  ⟨778793, 778819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c883 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 883*(883+1) ∧ 883*(883+1) < q ∧ q - p < 883 :=
  ⟨780553, 780583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c884 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 884*(884+1) ∧ 884*(884+1) < q ∧ q - p < 884 :=
  ⟨782339, 782371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c885 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 885*(885+1) ∧ 885*(885+1) < q ∧ q - p < 885 :=
  ⟨784109, 784117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c886 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 886*(886+1) ∧ 886*(886+1) < q ∧ q - p < 886 :=
  ⟨785879, 785903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c887 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 887*(887+1) ∧ 887*(887+1) < q ∧ q - p < 887 :=
  ⟨787649, 787667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c888 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 888*(888+1) ∧ 888*(888+1) < q ∧ q - p < 888 :=
  ⟨789419, 789443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c889 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 889*(889+1) ∧ 889*(889+1) < q ∧ q - p < 889 :=
  ⟨791209, 791227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c890 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 890*(890+1) ∧ 890*(890+1) < q ∧ q - p < 890 :=
  ⟨792989, 792991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c891 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 891*(891+1) ∧ 891*(891+1) < q ∧ q - p < 891 :=
  ⟨794749, 794779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c892 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 892*(892+1) ∧ 892*(892+1) < q ∧ q - p < 892 :=
  ⟨796553, 796561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c893 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 893*(893+1) ∧ 893*(893+1) < q ∧ q - p < 893 :=
  ⟨798331, 798373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c894 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 894*(894+1) ∧ 894*(894+1) < q ∧ q - p < 894 :=
  ⟨800123, 800131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c895 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 895*(895+1) ∧ 895*(895+1) < q ∧ q - p < 895 :=
  ⟨801883, 801947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c896 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 896*(896+1) ∧ 896*(896+1) < q ∧ q - p < 896 :=
  ⟨803687, 803717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c897 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 897*(897+1) ∧ 897*(897+1) < q ∧ q - p < 897 :=
  ⟨805501, 805507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c898 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 898*(898+1) ∧ 898*(898+1) < q ∧ q - p < 898 :=
  ⟨807299, 807337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c899 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 899*(899+1) ∧ 899*(899+1) < q ∧ q - p < 899 :=
  ⟨809093, 809101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c900 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 900*(900+1) ∧ 900*(900+1) < q ∧ q - p < 900 :=
  ⟨810893, 810907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c901 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 901*(901+1) ∧ 901*(901+1) < q ∧ q - p < 901 :=
  ⟨812701, 812711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c902 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 902*(902+1) ∧ 902*(902+1) < q ∧ q - p < 902 :=
  ⟨814501, 814531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c903 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 903*(903+1) ∧ 903*(903+1) < q ∧ q - p < 903 :=
  ⟨816271, 816317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c904 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 904*(904+1) ∧ 904*(904+1) < q ∧ q - p < 904 :=
  ⟨818113, 818123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c905 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 905*(905+1) ∧ 905*(905+1) < q ∧ q - p < 905 :=
  ⟨819913, 819937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c906 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 906*(906+1) ∧ 906*(906+1) < q ∧ q - p < 906 :=
  ⟨821741, 821747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c907 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 907*(907+1) ∧ 907*(907+1) < q ∧ q - p < 907 :=
  ⟨823553, 823573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c908 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 908*(908+1) ∧ 908*(908+1) < q ∧ q - p < 908 :=
  ⟨825361, 825389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c909 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 909*(909+1) ∧ 909*(909+1) < q ∧ q - p < 909 :=
  ⟨827161, 827213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c910 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 910*(910+1) ∧ 910*(910+1) < q ∧ q - p < 910 :=
  ⟨829001, 829013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c911 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 911*(911+1) ∧ 911*(911+1) < q ∧ q - p < 911 :=
  ⟨830827, 830833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c912 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 912*(912+1) ∧ 912*(912+1) < q ∧ q - p < 912 :=
  ⟨832639, 832673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c913 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 913*(913+1) ∧ 913*(913+1) < q ∧ q - p < 913 :=
  ⟨834469, 834487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c914 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 914*(914+1) ∧ 914*(914+1) < q ∧ q - p < 914 :=
  ⟨836299, 836317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c915 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 915*(915+1) ∧ 915*(915+1) < q ∧ q - p < 915 :=
  ⟨838139, 838141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c916 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 916*(916+1) ∧ 916*(916+1) < q ∧ q - p < 916 :=
  ⟨839963, 839981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c917 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 917*(917+1) ∧ 917*(917+1) < q ∧ q - p < 917 :=
  ⟨841801, 841849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c918 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 918*(918+1) ∧ 918*(918+1) < q ∧ q - p < 918 :=
  ⟨843629, 843643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c919 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 919*(919+1) ∧ 919*(919+1) < q ∧ q - p < 919 :=
  ⟨845459, 845489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c920 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 920*(920+1) ∧ 920*(920+1) < q ∧ q - p < 920 :=
  ⟨847309, 847321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c921 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 921*(921+1) ∧ 921*(921+1) < q ∧ q - p < 921 :=
  ⟨849161, 849179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c922 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 922*(922+1) ∧ 922*(922+1) < q ∧ q - p < 922 :=
  ⟨850979, 851009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c923 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 923*(923+1) ∧ 923*(923+1) < q ∧ q - p < 923 :=
  ⟨852851, 852857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c924 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 924*(924+1) ∧ 924*(924+1) < q ∧ q - p < 924 :=
  ⟨854683, 854713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c925 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 925*(925+1) ∧ 925*(925+1) < q ∧ q - p < 925 :=
  ⟨856549, 856553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c926 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 926*(926+1) ∧ 926*(926+1) < q ∧ q - p < 926 :=
  ⟨858397, 858427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c927 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 927*(927+1) ∧ 927*(927+1) < q ∧ q - p < 927 :=
  ⟨860239, 860257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c928 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 928*(928+1) ∧ 928*(928+1) < q ∧ q - p < 928 :=
  ⟨862097, 862117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c929 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 929*(929+1) ∧ 929*(929+1) < q ∧ q - p < 929 :=
  ⟨863959, 863983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c930 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 930*(930+1) ∧ 930*(930+1) < q ∧ q - p < 930 :=
  ⟨865829, 865847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c931 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 931*(931+1) ∧ 931*(931+1) < q ∧ q - p < 931 :=
  ⟨867689, 867701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c932 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 932*(932+1) ∧ 932*(932+1) < q ∧ q - p < 932 :=
  ⟨869551, 869563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c933 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 933*(933+1) ∧ 933*(933+1) < q ∧ q - p < 933 :=
  ⟨871393, 871439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c934 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 934*(934+1) ∧ 934*(934+1) < q ∧ q - p < 934 :=
  ⟨873263, 873293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c935 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 935*(935+1) ∧ 935*(935+1) < q ∧ q - p < 935 :=
  ⟨875141, 875183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c936 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 936*(936+1) ∧ 936*(936+1) < q ∧ q - p < 936 :=
  ⟨877027, 877043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c937 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 937*(937+1) ∧ 937*(937+1) < q ∧ q - p < 937 :=
  ⟨878893, 878929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c938 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 938*(938+1) ∧ 938*(938+1) < q ∧ q - p < 938 :=
  ⟨880751, 880793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c939 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 939*(939+1) ∧ 939*(939+1) < q ∧ q - p < 939 :=
  ⟨882659, 882697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c940 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 940*(940+1) ∧ 940*(940+1) < q ∧ q - p < 940 :=
  ⟨884537, 884573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c941 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 941*(941+1) ∧ 941*(941+1) < q ∧ q - p < 941 :=
  ⟨886421, 886427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c942 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 942*(942+1) ∧ 942*(942+1) < q ∧ q - p < 942 :=
  ⟨888287, 888313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c943 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 943*(943+1) ∧ 943*(943+1) < q ∧ q - p < 943 :=
  ⟨890177, 890221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c944 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 944*(944+1) ∧ 944*(944+1) < q ∧ q - p < 944 :=
  ⟨892079, 892091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c945 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 945*(945+1) ∧ 945*(945+1) < q ∧ q - p < 945 :=
  ⟨893939, 893989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c946 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 946*(946+1) ∧ 946*(946+1) < q ∧ q - p < 946 :=
  ⟨895861, 895879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c947 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 947*(947+1) ∧ 947*(947+1) < q ∧ q - p < 947 :=
  ⟨897751, 897779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c948 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 948*(948+1) ∧ 948*(948+1) < q ∧ q - p < 948 :=
  ⟨899617, 899659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c949 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 949*(949+1) ∧ 949*(949+1) < q ∧ q - p < 949 :=
  ⟨901547, 901567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c950 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 950*(950+1) ∧ 950*(950+1) < q ∧ q - p < 950 :=
  ⟨903449, 903451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c951 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 951*(951+1) ∧ 951*(951+1) < q ∧ q - p < 951 :=
  ⟨905347, 905381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c952 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 952*(952+1) ∧ 952*(952+1) < q ∧ q - p < 952 :=
  ⟨907237, 907259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c953 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 953*(953+1) ∧ 953*(953+1) < q ∧ q - p < 953 :=
  ⟨909151, 909173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c954 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 954*(954+1) ∧ 954*(954+1) < q ∧ q - p < 954 :=
  ⟨911063, 911077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c955 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 955*(955+1) ∧ 955*(955+1) < q ∧ q - p < 955 :=
  ⟨912979, 912991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c956 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 956*(956+1) ∧ 956*(956+1) < q ∧ q - p < 956 :=
  ⟨914891, 914897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c957 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 957*(957+1) ∧ 957*(957+1) < q ∧ q - p < 957 :=
  ⟨916787, 916831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c958 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 958*(958+1) ∧ 958*(958+1) < q ∧ q - p < 958 :=
  ⟨918683, 918733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c959 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 959*(959+1) ∧ 959*(959+1) < q ∧ q - p < 959 :=
  ⟨920609, 920641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c960 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 960*(960+1) ∧ 960*(960+1) < q ∧ q - p < 960 :=
  ⟨922549, 922561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c961 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 961*(961+1) ∧ 961*(961+1) < q ∧ q - p < 961 :=
  ⟨924463, 924493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c962 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 962*(962+1) ∧ 962*(962+1) < q ∧ q - p < 962 :=
  ⟨926399, 926411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c963 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 963*(963+1) ∧ 963*(963+1) < q ∧ q - p < 963 :=
  ⟨928331, 928337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c964 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 964*(964+1) ∧ 964*(964+1) < q ∧ q - p < 964 :=
  ⟨930229, 930269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c965 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 965*(965+1) ∧ 965*(965+1) < q ∧ q - p < 965 :=
  ⟨932189, 932203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c966 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 966*(966+1) ∧ 966*(966+1) < q ∧ q - p < 966 :=
  ⟨934121, 934127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c967 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 967*(967+1) ∧ 967*(967+1) < q ∧ q - p < 967 :=
  ⟨936053, 936097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c968 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 968*(968+1) ∧ 968*(968+1) < q ∧ q - p < 968 :=
  ⟨937991, 938017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c969 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 969*(969+1) ∧ 969*(969+1) < q ∧ q - p < 969 :=
  ⟨939923, 939931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c970 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 970*(970+1) ∧ 970*(970+1) < q ∧ q - p < 970 :=
  ⟨941861, 941879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c971 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 971*(971+1) ∧ 971*(971+1) < q ∧ q - p < 971 :=
  ⟨943801, 943819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c972 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 972*(972+1) ∧ 972*(972+1) < q ∧ q - p < 972 :=
  ⟨945739, 945767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c973 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 973*(973+1) ∧ 973*(973+1) < q ∧ q - p < 973 :=
  ⟨947659, 947707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c974 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 974*(974+1) ∧ 974*(974+1) < q ∧ q - p < 974 :=
  ⟨949649, 949651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c975 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 975*(975+1) ∧ 975*(975+1) < q ∧ q - p < 975 :=
  ⟨951589, 951623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c976 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 976*(976+1) ∧ 976*(976+1) < q ∧ q - p < 976 :=
  ⟨953551, 953567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c977 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 977*(977+1) ∧ 977*(977+1) < q ∧ q - p < 977 :=
  ⟨955501, 955511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c978 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 978*(978+1) ∧ 978*(978+1) < q ∧ q - p < 978 :=
  ⟨957433, 957499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c979 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 979*(979+1) ∧ 979*(979+1) < q ∧ q - p < 979 :=
  ⟨959389, 959449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c980 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 980*(980+1) ∧ 980*(980+1) < q ∧ q - p < 980 :=
  ⟨961339, 961393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c981 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 981*(981+1) ∧ 981*(981+1) < q ∧ q - p < 981 :=
  ⟨963341, 963343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c982 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 982*(982+1) ∧ 982*(982+1) < q ∧ q - p < 982 :=
  ⟨965303, 965317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c983 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 983*(983+1) ∧ 983*(983+1) < q ∧ q - p < 983 :=
  ⟨967261, 967289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c984 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 984*(984+1) ∧ 984*(984+1) < q ∧ q - p < 984 :=
  ⟨969239, 969253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c985 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 985*(985+1) ∧ 985*(985+1) < q ∧ q - p < 985 :=
  ⟨971207, 971237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c986 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 986*(986+1) ∧ 986*(986+1) < q ∧ q - p < 986 :=
  ⟨973177, 973187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c987 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 987*(987+1) ∧ 987*(987+1) < q ∧ q - p < 987 :=
  ⟨975151, 975157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c988 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 988*(988+1) ∧ 988*(988+1) < q ∧ q - p < 988 :=
  ⟨977107, 977147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c989 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 989*(989+1) ∧ 989*(989+1) < q ∧ q - p < 989 :=
  ⟨979109, 979117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c990 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 990*(990+1) ∧ 990*(990+1) < q ∧ q - p < 990 :=
  ⟨981077, 981091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c991 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 991*(991+1) ∧ 991*(991+1) < q ∧ q - p < 991 :=
  ⟨983069, 983083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c992 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 992*(992+1) ∧ 992*(992+1) < q ∧ q - p < 992 :=
  ⟨985027, 985057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c993 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 993*(993+1) ∧ 993*(993+1) < q ∧ q - p < 993 :=
  ⟨987029, 987043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c994 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 994*(994+1) ∧ 994*(994+1) < q ∧ q - p < 994 :=
  ⟨989029, 989059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c995 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 995*(995+1) ∧ 995*(995+1) < q ∧ q - p < 995 :=
  ⟨991009, 991027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c996 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 996*(996+1) ∧ 996*(996+1) < q ∧ q - p < 996 :=
  ⟨993011, 993037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c997 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 997*(997+1) ∧ 997*(997+1) < q ∧ q - p < 997 :=
  ⟨994997, 995009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c998 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 998*(998+1) ∧ 998*(998+1) < q ∧ q - p < 998 :=
  ⟨997001, 997013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c999 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 999*(999+1) ∧ 999*(999+1) < q ∧ q - p < 999 :=
  ⟨998989, 999007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma H2c1000 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1000*(1000+1) ∧ 1000*(1000+1) < q ∧ q - p < 1000 :=
  ⟨1000999, 1001003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxRecDepth 10000 in
private lemma H1_range (k : ℕ) (h1 : 12 ≤ k) (h2 : k ≤ 1000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q - p < k := by
  interval_cases k
  · exact H1c12
  · exact H1c13
  · exact H1c14
  · exact H1c15
  · exact H1c16
  · exact H1c17
  · exact H1c18
  · exact H1c19
  · exact H1c20
  · exact H1c21
  · exact H1c22
  · exact H1c23
  · exact H1c24
  · exact H1c25
  · exact H1c26
  · exact H1c27
  · exact H1c28
  · exact H1c29
  · exact H1c30
  · exact H1c31
  · exact H1c32
  · exact H1c33
  · exact H1c34
  · exact H1c35
  · exact H1c36
  · exact H1c37
  · exact H1c38
  · exact H1c39
  · exact H1c40
  · exact H1c41
  · exact H1c42
  · exact H1c43
  · exact H1c44
  · exact H1c45
  · exact H1c46
  · exact H1c47
  · exact H1c48
  · exact H1c49
  · exact H1c50
  · exact H1c51
  · exact H1c52
  · exact H1c53
  · exact H1c54
  · exact H1c55
  · exact H1c56
  · exact H1c57
  · exact H1c58
  · exact H1c59
  · exact H1c60
  · exact H1c61
  · exact H1c62
  · exact H1c63
  · exact H1c64
  · exact H1c65
  · exact H1c66
  · exact H1c67
  · exact H1c68
  · exact H1c69
  · exact H1c70
  · exact H1c71
  · exact H1c72
  · exact H1c73
  · exact H1c74
  · exact H1c75
  · exact H1c76
  · exact H1c77
  · exact H1c78
  · exact H1c79
  · exact H1c80
  · exact H1c81
  · exact H1c82
  · exact H1c83
  · exact H1c84
  · exact H1c85
  · exact H1c86
  · exact H1c87
  · exact H1c88
  · exact H1c89
  · exact H1c90
  · exact H1c91
  · exact H1c92
  · exact H1c93
  · exact H1c94
  · exact H1c95
  · exact H1c96
  · exact H1c97
  · exact H1c98
  · exact H1c99
  · exact H1c100
  · exact H1c101
  · exact H1c102
  · exact H1c103
  · exact H1c104
  · exact H1c105
  · exact H1c106
  · exact H1c107
  · exact H1c108
  · exact H1c109
  · exact H1c110
  · exact H1c111
  · exact H1c112
  · exact H1c113
  · exact H1c114
  · exact H1c115
  · exact H1c116
  · exact H1c117
  · exact H1c118
  · exact H1c119
  · exact H1c120
  · exact H1c121
  · exact H1c122
  · exact H1c123
  · exact H1c124
  · exact H1c125
  · exact H1c126
  · exact H1c127
  · exact H1c128
  · exact H1c129
  · exact H1c130
  · exact H1c131
  · exact H1c132
  · exact H1c133
  · exact H1c134
  · exact H1c135
  · exact H1c136
  · exact H1c137
  · exact H1c138
  · exact H1c139
  · exact H1c140
  · exact H1c141
  · exact H1c142
  · exact H1c143
  · exact H1c144
  · exact H1c145
  · exact H1c146
  · exact H1c147
  · exact H1c148
  · exact H1c149
  · exact H1c150
  · exact H1c151
  · exact H1c152
  · exact H1c153
  · exact H1c154
  · exact H1c155
  · exact H1c156
  · exact H1c157
  · exact H1c158
  · exact H1c159
  · exact H1c160
  · exact H1c161
  · exact H1c162
  · exact H1c163
  · exact H1c164
  · exact H1c165
  · exact H1c166
  · exact H1c167
  · exact H1c168
  · exact H1c169
  · exact H1c170
  · exact H1c171
  · exact H1c172
  · exact H1c173
  · exact H1c174
  · exact H1c175
  · exact H1c176
  · exact H1c177
  · exact H1c178
  · exact H1c179
  · exact H1c180
  · exact H1c181
  · exact H1c182
  · exact H1c183
  · exact H1c184
  · exact H1c185
  · exact H1c186
  · exact H1c187
  · exact H1c188
  · exact H1c189
  · exact H1c190
  · exact H1c191
  · exact H1c192
  · exact H1c193
  · exact H1c194
  · exact H1c195
  · exact H1c196
  · exact H1c197
  · exact H1c198
  · exact H1c199
  · exact H1c200
  · exact H1c201
  · exact H1c202
  · exact H1c203
  · exact H1c204
  · exact H1c205
  · exact H1c206
  · exact H1c207
  · exact H1c208
  · exact H1c209
  · exact H1c210
  · exact H1c211
  · exact H1c212
  · exact H1c213
  · exact H1c214
  · exact H1c215
  · exact H1c216
  · exact H1c217
  · exact H1c218
  · exact H1c219
  · exact H1c220
  · exact H1c221
  · exact H1c222
  · exact H1c223
  · exact H1c224
  · exact H1c225
  · exact H1c226
  · exact H1c227
  · exact H1c228
  · exact H1c229
  · exact H1c230
  · exact H1c231
  · exact H1c232
  · exact H1c233
  · exact H1c234
  · exact H1c235
  · exact H1c236
  · exact H1c237
  · exact H1c238
  · exact H1c239
  · exact H1c240
  · exact H1c241
  · exact H1c242
  · exact H1c243
  · exact H1c244
  · exact H1c245
  · exact H1c246
  · exact H1c247
  · exact H1c248
  · exact H1c249
  · exact H1c250
  · exact H1c251
  · exact H1c252
  · exact H1c253
  · exact H1c254
  · exact H1c255
  · exact H1c256
  · exact H1c257
  · exact H1c258
  · exact H1c259
  · exact H1c260
  · exact H1c261
  · exact H1c262
  · exact H1c263
  · exact H1c264
  · exact H1c265
  · exact H1c266
  · exact H1c267
  · exact H1c268
  · exact H1c269
  · exact H1c270
  · exact H1c271
  · exact H1c272
  · exact H1c273
  · exact H1c274
  · exact H1c275
  · exact H1c276
  · exact H1c277
  · exact H1c278
  · exact H1c279
  · exact H1c280
  · exact H1c281
  · exact H1c282
  · exact H1c283
  · exact H1c284
  · exact H1c285
  · exact H1c286
  · exact H1c287
  · exact H1c288
  · exact H1c289
  · exact H1c290
  · exact H1c291
  · exact H1c292
  · exact H1c293
  · exact H1c294
  · exact H1c295
  · exact H1c296
  · exact H1c297
  · exact H1c298
  · exact H1c299
  · exact H1c300
  · exact H1c301
  · exact H1c302
  · exact H1c303
  · exact H1c304
  · exact H1c305
  · exact H1c306
  · exact H1c307
  · exact H1c308
  · exact H1c309
  · exact H1c310
  · exact H1c311
  · exact H1c312
  · exact H1c313
  · exact H1c314
  · exact H1c315
  · exact H1c316
  · exact H1c317
  · exact H1c318
  · exact H1c319
  · exact H1c320
  · exact H1c321
  · exact H1c322
  · exact H1c323
  · exact H1c324
  · exact H1c325
  · exact H1c326
  · exact H1c327
  · exact H1c328
  · exact H1c329
  · exact H1c330
  · exact H1c331
  · exact H1c332
  · exact H1c333
  · exact H1c334
  · exact H1c335
  · exact H1c336
  · exact H1c337
  · exact H1c338
  · exact H1c339
  · exact H1c340
  · exact H1c341
  · exact H1c342
  · exact H1c343
  · exact H1c344
  · exact H1c345
  · exact H1c346
  · exact H1c347
  · exact H1c348
  · exact H1c349
  · exact H1c350
  · exact H1c351
  · exact H1c352
  · exact H1c353
  · exact H1c354
  · exact H1c355
  · exact H1c356
  · exact H1c357
  · exact H1c358
  · exact H1c359
  · exact H1c360
  · exact H1c361
  · exact H1c362
  · exact H1c363
  · exact H1c364
  · exact H1c365
  · exact H1c366
  · exact H1c367
  · exact H1c368
  · exact H1c369
  · exact H1c370
  · exact H1c371
  · exact H1c372
  · exact H1c373
  · exact H1c374
  · exact H1c375
  · exact H1c376
  · exact H1c377
  · exact H1c378
  · exact H1c379
  · exact H1c380
  · exact H1c381
  · exact H1c382
  · exact H1c383
  · exact H1c384
  · exact H1c385
  · exact H1c386
  · exact H1c387
  · exact H1c388
  · exact H1c389
  · exact H1c390
  · exact H1c391
  · exact H1c392
  · exact H1c393
  · exact H1c394
  · exact H1c395
  · exact H1c396
  · exact H1c397
  · exact H1c398
  · exact H1c399
  · exact H1c400
  · exact H1c401
  · exact H1c402
  · exact H1c403
  · exact H1c404
  · exact H1c405
  · exact H1c406
  · exact H1c407
  · exact H1c408
  · exact H1c409
  · exact H1c410
  · exact H1c411
  · exact H1c412
  · exact H1c413
  · exact H1c414
  · exact H1c415
  · exact H1c416
  · exact H1c417
  · exact H1c418
  · exact H1c419
  · exact H1c420
  · exact H1c421
  · exact H1c422
  · exact H1c423
  · exact H1c424
  · exact H1c425
  · exact H1c426
  · exact H1c427
  · exact H1c428
  · exact H1c429
  · exact H1c430
  · exact H1c431
  · exact H1c432
  · exact H1c433
  · exact H1c434
  · exact H1c435
  · exact H1c436
  · exact H1c437
  · exact H1c438
  · exact H1c439
  · exact H1c440
  · exact H1c441
  · exact H1c442
  · exact H1c443
  · exact H1c444
  · exact H1c445
  · exact H1c446
  · exact H1c447
  · exact H1c448
  · exact H1c449
  · exact H1c450
  · exact H1c451
  · exact H1c452
  · exact H1c453
  · exact H1c454
  · exact H1c455
  · exact H1c456
  · exact H1c457
  · exact H1c458
  · exact H1c459
  · exact H1c460
  · exact H1c461
  · exact H1c462
  · exact H1c463
  · exact H1c464
  · exact H1c465
  · exact H1c466
  · exact H1c467
  · exact H1c468
  · exact H1c469
  · exact H1c470
  · exact H1c471
  · exact H1c472
  · exact H1c473
  · exact H1c474
  · exact H1c475
  · exact H1c476
  · exact H1c477
  · exact H1c478
  · exact H1c479
  · exact H1c480
  · exact H1c481
  · exact H1c482
  · exact H1c483
  · exact H1c484
  · exact H1c485
  · exact H1c486
  · exact H1c487
  · exact H1c488
  · exact H1c489
  · exact H1c490
  · exact H1c491
  · exact H1c492
  · exact H1c493
  · exact H1c494
  · exact H1c495
  · exact H1c496
  · exact H1c497
  · exact H1c498
  · exact H1c499
  · exact H1c500
  · exact H1c501
  · exact H1c502
  · exact H1c503
  · exact H1c504
  · exact H1c505
  · exact H1c506
  · exact H1c507
  · exact H1c508
  · exact H1c509
  · exact H1c510
  · exact H1c511
  · exact H1c512
  · exact H1c513
  · exact H1c514
  · exact H1c515
  · exact H1c516
  · exact H1c517
  · exact H1c518
  · exact H1c519
  · exact H1c520
  · exact H1c521
  · exact H1c522
  · exact H1c523
  · exact H1c524
  · exact H1c525
  · exact H1c526
  · exact H1c527
  · exact H1c528
  · exact H1c529
  · exact H1c530
  · exact H1c531
  · exact H1c532
  · exact H1c533
  · exact H1c534
  · exact H1c535
  · exact H1c536
  · exact H1c537
  · exact H1c538
  · exact H1c539
  · exact H1c540
  · exact H1c541
  · exact H1c542
  · exact H1c543
  · exact H1c544
  · exact H1c545
  · exact H1c546
  · exact H1c547
  · exact H1c548
  · exact H1c549
  · exact H1c550
  · exact H1c551
  · exact H1c552
  · exact H1c553
  · exact H1c554
  · exact H1c555
  · exact H1c556
  · exact H1c557
  · exact H1c558
  · exact H1c559
  · exact H1c560
  · exact H1c561
  · exact H1c562
  · exact H1c563
  · exact H1c564
  · exact H1c565
  · exact H1c566
  · exact H1c567
  · exact H1c568
  · exact H1c569
  · exact H1c570
  · exact H1c571
  · exact H1c572
  · exact H1c573
  · exact H1c574
  · exact H1c575
  · exact H1c576
  · exact H1c577
  · exact H1c578
  · exact H1c579
  · exact H1c580
  · exact H1c581
  · exact H1c582
  · exact H1c583
  · exact H1c584
  · exact H1c585
  · exact H1c586
  · exact H1c587
  · exact H1c588
  · exact H1c589
  · exact H1c590
  · exact H1c591
  · exact H1c592
  · exact H1c593
  · exact H1c594
  · exact H1c595
  · exact H1c596
  · exact H1c597
  · exact H1c598
  · exact H1c599
  · exact H1c600
  · exact H1c601
  · exact H1c602
  · exact H1c603
  · exact H1c604
  · exact H1c605
  · exact H1c606
  · exact H1c607
  · exact H1c608
  · exact H1c609
  · exact H1c610
  · exact H1c611
  · exact H1c612
  · exact H1c613
  · exact H1c614
  · exact H1c615
  · exact H1c616
  · exact H1c617
  · exact H1c618
  · exact H1c619
  · exact H1c620
  · exact H1c621
  · exact H1c622
  · exact H1c623
  · exact H1c624
  · exact H1c625
  · exact H1c626
  · exact H1c627
  · exact H1c628
  · exact H1c629
  · exact H1c630
  · exact H1c631
  · exact H1c632
  · exact H1c633
  · exact H1c634
  · exact H1c635
  · exact H1c636
  · exact H1c637
  · exact H1c638
  · exact H1c639
  · exact H1c640
  · exact H1c641
  · exact H1c642
  · exact H1c643
  · exact H1c644
  · exact H1c645
  · exact H1c646
  · exact H1c647
  · exact H1c648
  · exact H1c649
  · exact H1c650
  · exact H1c651
  · exact H1c652
  · exact H1c653
  · exact H1c654
  · exact H1c655
  · exact H1c656
  · exact H1c657
  · exact H1c658
  · exact H1c659
  · exact H1c660
  · exact H1c661
  · exact H1c662
  · exact H1c663
  · exact H1c664
  · exact H1c665
  · exact H1c666
  · exact H1c667
  · exact H1c668
  · exact H1c669
  · exact H1c670
  · exact H1c671
  · exact H1c672
  · exact H1c673
  · exact H1c674
  · exact H1c675
  · exact H1c676
  · exact H1c677
  · exact H1c678
  · exact H1c679
  · exact H1c680
  · exact H1c681
  · exact H1c682
  · exact H1c683
  · exact H1c684
  · exact H1c685
  · exact H1c686
  · exact H1c687
  · exact H1c688
  · exact H1c689
  · exact H1c690
  · exact H1c691
  · exact H1c692
  · exact H1c693
  · exact H1c694
  · exact H1c695
  · exact H1c696
  · exact H1c697
  · exact H1c698
  · exact H1c699
  · exact H1c700
  · exact H1c701
  · exact H1c702
  · exact H1c703
  · exact H1c704
  · exact H1c705
  · exact H1c706
  · exact H1c707
  · exact H1c708
  · exact H1c709
  · exact H1c710
  · exact H1c711
  · exact H1c712
  · exact H1c713
  · exact H1c714
  · exact H1c715
  · exact H1c716
  · exact H1c717
  · exact H1c718
  · exact H1c719
  · exact H1c720
  · exact H1c721
  · exact H1c722
  · exact H1c723
  · exact H1c724
  · exact H1c725
  · exact H1c726
  · exact H1c727
  · exact H1c728
  · exact H1c729
  · exact H1c730
  · exact H1c731
  · exact H1c732
  · exact H1c733
  · exact H1c734
  · exact H1c735
  · exact H1c736
  · exact H1c737
  · exact H1c738
  · exact H1c739
  · exact H1c740
  · exact H1c741
  · exact H1c742
  · exact H1c743
  · exact H1c744
  · exact H1c745
  · exact H1c746
  · exact H1c747
  · exact H1c748
  · exact H1c749
  · exact H1c750
  · exact H1c751
  · exact H1c752
  · exact H1c753
  · exact H1c754
  · exact H1c755
  · exact H1c756
  · exact H1c757
  · exact H1c758
  · exact H1c759
  · exact H1c760
  · exact H1c761
  · exact H1c762
  · exact H1c763
  · exact H1c764
  · exact H1c765
  · exact H1c766
  · exact H1c767
  · exact H1c768
  · exact H1c769
  · exact H1c770
  · exact H1c771
  · exact H1c772
  · exact H1c773
  · exact H1c774
  · exact H1c775
  · exact H1c776
  · exact H1c777
  · exact H1c778
  · exact H1c779
  · exact H1c780
  · exact H1c781
  · exact H1c782
  · exact H1c783
  · exact H1c784
  · exact H1c785
  · exact H1c786
  · exact H1c787
  · exact H1c788
  · exact H1c789
  · exact H1c790
  · exact H1c791
  · exact H1c792
  · exact H1c793
  · exact H1c794
  · exact H1c795
  · exact H1c796
  · exact H1c797
  · exact H1c798
  · exact H1c799
  · exact H1c800
  · exact H1c801
  · exact H1c802
  · exact H1c803
  · exact H1c804
  · exact H1c805
  · exact H1c806
  · exact H1c807
  · exact H1c808
  · exact H1c809
  · exact H1c810
  · exact H1c811
  · exact H1c812
  · exact H1c813
  · exact H1c814
  · exact H1c815
  · exact H1c816
  · exact H1c817
  · exact H1c818
  · exact H1c819
  · exact H1c820
  · exact H1c821
  · exact H1c822
  · exact H1c823
  · exact H1c824
  · exact H1c825
  · exact H1c826
  · exact H1c827
  · exact H1c828
  · exact H1c829
  · exact H1c830
  · exact H1c831
  · exact H1c832
  · exact H1c833
  · exact H1c834
  · exact H1c835
  · exact H1c836
  · exact H1c837
  · exact H1c838
  · exact H1c839
  · exact H1c840
  · exact H1c841
  · exact H1c842
  · exact H1c843
  · exact H1c844
  · exact H1c845
  · exact H1c846
  · exact H1c847
  · exact H1c848
  · exact H1c849
  · exact H1c850
  · exact H1c851
  · exact H1c852
  · exact H1c853
  · exact H1c854
  · exact H1c855
  · exact H1c856
  · exact H1c857
  · exact H1c858
  · exact H1c859
  · exact H1c860
  · exact H1c861
  · exact H1c862
  · exact H1c863
  · exact H1c864
  · exact H1c865
  · exact H1c866
  · exact H1c867
  · exact H1c868
  · exact H1c869
  · exact H1c870
  · exact H1c871
  · exact H1c872
  · exact H1c873
  · exact H1c874
  · exact H1c875
  · exact H1c876
  · exact H1c877
  · exact H1c878
  · exact H1c879
  · exact H1c880
  · exact H1c881
  · exact H1c882
  · exact H1c883
  · exact H1c884
  · exact H1c885
  · exact H1c886
  · exact H1c887
  · exact H1c888
  · exact H1c889
  · exact H1c890
  · exact H1c891
  · exact H1c892
  · exact H1c893
  · exact H1c894
  · exact H1c895
  · exact H1c896
  · exact H1c897
  · exact H1c898
  · exact H1c899
  · exact H1c900
  · exact H1c901
  · exact H1c902
  · exact H1c903
  · exact H1c904
  · exact H1c905
  · exact H1c906
  · exact H1c907
  · exact H1c908
  · exact H1c909
  · exact H1c910
  · exact H1c911
  · exact H1c912
  · exact H1c913
  · exact H1c914
  · exact H1c915
  · exact H1c916
  · exact H1c917
  · exact H1c918
  · exact H1c919
  · exact H1c920
  · exact H1c921
  · exact H1c922
  · exact H1c923
  · exact H1c924
  · exact H1c925
  · exact H1c926
  · exact H1c927
  · exact H1c928
  · exact H1c929
  · exact H1c930
  · exact H1c931
  · exact H1c932
  · exact H1c933
  · exact H1c934
  · exact H1c935
  · exact H1c936
  · exact H1c937
  · exact H1c938
  · exact H1c939
  · exact H1c940
  · exact H1c941
  · exact H1c942
  · exact H1c943
  · exact H1c944
  · exact H1c945
  · exact H1c946
  · exact H1c947
  · exact H1c948
  · exact H1c949
  · exact H1c950
  · exact H1c951
  · exact H1c952
  · exact H1c953
  · exact H1c954
  · exact H1c955
  · exact H1c956
  · exact H1c957
  · exact H1c958
  · exact H1c959
  · exact H1c960
  · exact H1c961
  · exact H1c962
  · exact H1c963
  · exact H1c964
  · exact H1c965
  · exact H1c966
  · exact H1c967
  · exact H1c968
  · exact H1c969
  · exact H1c970
  · exact H1c971
  · exact H1c972
  · exact H1c973
  · exact H1c974
  · exact H1c975
  · exact H1c976
  · exact H1c977
  · exact H1c978
  · exact H1c979
  · exact H1c980
  · exact H1c981
  · exact H1c982
  · exact H1c983
  · exact H1c984
  · exact H1c985
  · exact H1c986
  · exact H1c987
  · exact H1c988
  · exact H1c989
  · exact H1c990
  · exact H1c991
  · exact H1c992
  · exact H1c993
  · exact H1c994
  · exact H1c995
  · exact H1c996
  · exact H1c997
  · exact H1c998
  · exact H1c999
  · exact H1c1000

set_option maxRecDepth 10000 in
private lemma H2_range (k : ℕ) (h1 : 11 ≤ k) (h2 : k ≤ 1000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q - p < k := by
  interval_cases k
  · exact H2c11
  · exact H2c12
  · exact H2c13
  · exact H2c14
  · exact H2c15
  · exact H2c16
  · exact H2c17
  · exact H2c18
  · exact H2c19
  · exact H2c20
  · exact H2c21
  · exact H2c22
  · exact H2c23
  · exact H2c24
  · exact H2c25
  · exact H2c26
  · exact H2c27
  · exact H2c28
  · exact H2c29
  · exact H2c30
  · exact H2c31
  · exact H2c32
  · exact H2c33
  · exact H2c34
  · exact H2c35
  · exact H2c36
  · exact H2c37
  · exact H2c38
  · exact H2c39
  · exact H2c40
  · exact H2c41
  · exact H2c42
  · exact H2c43
  · exact H2c44
  · exact H2c45
  · exact H2c46
  · exact H2c47
  · exact H2c48
  · exact H2c49
  · exact H2c50
  · exact H2c51
  · exact H2c52
  · exact H2c53
  · exact H2c54
  · exact H2c55
  · exact H2c56
  · exact H2c57
  · exact H2c58
  · exact H2c59
  · exact H2c60
  · exact H2c61
  · exact H2c62
  · exact H2c63
  · exact H2c64
  · exact H2c65
  · exact H2c66
  · exact H2c67
  · exact H2c68
  · exact H2c69
  · exact H2c70
  · exact H2c71
  · exact H2c72
  · exact H2c73
  · exact H2c74
  · exact H2c75
  · exact H2c76
  · exact H2c77
  · exact H2c78
  · exact H2c79
  · exact H2c80
  · exact H2c81
  · exact H2c82
  · exact H2c83
  · exact H2c84
  · exact H2c85
  · exact H2c86
  · exact H2c87
  · exact H2c88
  · exact H2c89
  · exact H2c90
  · exact H2c91
  · exact H2c92
  · exact H2c93
  · exact H2c94
  · exact H2c95
  · exact H2c96
  · exact H2c97
  · exact H2c98
  · exact H2c99
  · exact H2c100
  · exact H2c101
  · exact H2c102
  · exact H2c103
  · exact H2c104
  · exact H2c105
  · exact H2c106
  · exact H2c107
  · exact H2c108
  · exact H2c109
  · exact H2c110
  · exact H2c111
  · exact H2c112
  · exact H2c113
  · exact H2c114
  · exact H2c115
  · exact H2c116
  · exact H2c117
  · exact H2c118
  · exact H2c119
  · exact H2c120
  · exact H2c121
  · exact H2c122
  · exact H2c123
  · exact H2c124
  · exact H2c125
  · exact H2c126
  · exact H2c127
  · exact H2c128
  · exact H2c129
  · exact H2c130
  · exact H2c131
  · exact H2c132
  · exact H2c133
  · exact H2c134
  · exact H2c135
  · exact H2c136
  · exact H2c137
  · exact H2c138
  · exact H2c139
  · exact H2c140
  · exact H2c141
  · exact H2c142
  · exact H2c143
  · exact H2c144
  · exact H2c145
  · exact H2c146
  · exact H2c147
  · exact H2c148
  · exact H2c149
  · exact H2c150
  · exact H2c151
  · exact H2c152
  · exact H2c153
  · exact H2c154
  · exact H2c155
  · exact H2c156
  · exact H2c157
  · exact H2c158
  · exact H2c159
  · exact H2c160
  · exact H2c161
  · exact H2c162
  · exact H2c163
  · exact H2c164
  · exact H2c165
  · exact H2c166
  · exact H2c167
  · exact H2c168
  · exact H2c169
  · exact H2c170
  · exact H2c171
  · exact H2c172
  · exact H2c173
  · exact H2c174
  · exact H2c175
  · exact H2c176
  · exact H2c177
  · exact H2c178
  · exact H2c179
  · exact H2c180
  · exact H2c181
  · exact H2c182
  · exact H2c183
  · exact H2c184
  · exact H2c185
  · exact H2c186
  · exact H2c187
  · exact H2c188
  · exact H2c189
  · exact H2c190
  · exact H2c191
  · exact H2c192
  · exact H2c193
  · exact H2c194
  · exact H2c195
  · exact H2c196
  · exact H2c197
  · exact H2c198
  · exact H2c199
  · exact H2c200
  · exact H2c201
  · exact H2c202
  · exact H2c203
  · exact H2c204
  · exact H2c205
  · exact H2c206
  · exact H2c207
  · exact H2c208
  · exact H2c209
  · exact H2c210
  · exact H2c211
  · exact H2c212
  · exact H2c213
  · exact H2c214
  · exact H2c215
  · exact H2c216
  · exact H2c217
  · exact H2c218
  · exact H2c219
  · exact H2c220
  · exact H2c221
  · exact H2c222
  · exact H2c223
  · exact H2c224
  · exact H2c225
  · exact H2c226
  · exact H2c227
  · exact H2c228
  · exact H2c229
  · exact H2c230
  · exact H2c231
  · exact H2c232
  · exact H2c233
  · exact H2c234
  · exact H2c235
  · exact H2c236
  · exact H2c237
  · exact H2c238
  · exact H2c239
  · exact H2c240
  · exact H2c241
  · exact H2c242
  · exact H2c243
  · exact H2c244
  · exact H2c245
  · exact H2c246
  · exact H2c247
  · exact H2c248
  · exact H2c249
  · exact H2c250
  · exact H2c251
  · exact H2c252
  · exact H2c253
  · exact H2c254
  · exact H2c255
  · exact H2c256
  · exact H2c257
  · exact H2c258
  · exact H2c259
  · exact H2c260
  · exact H2c261
  · exact H2c262
  · exact H2c263
  · exact H2c264
  · exact H2c265
  · exact H2c266
  · exact H2c267
  · exact H2c268
  · exact H2c269
  · exact H2c270
  · exact H2c271
  · exact H2c272
  · exact H2c273
  · exact H2c274
  · exact H2c275
  · exact H2c276
  · exact H2c277
  · exact H2c278
  · exact H2c279
  · exact H2c280
  · exact H2c281
  · exact H2c282
  · exact H2c283
  · exact H2c284
  · exact H2c285
  · exact H2c286
  · exact H2c287
  · exact H2c288
  · exact H2c289
  · exact H2c290
  · exact H2c291
  · exact H2c292
  · exact H2c293
  · exact H2c294
  · exact H2c295
  · exact H2c296
  · exact H2c297
  · exact H2c298
  · exact H2c299
  · exact H2c300
  · exact H2c301
  · exact H2c302
  · exact H2c303
  · exact H2c304
  · exact H2c305
  · exact H2c306
  · exact H2c307
  · exact H2c308
  · exact H2c309
  · exact H2c310
  · exact H2c311
  · exact H2c312
  · exact H2c313
  · exact H2c314
  · exact H2c315
  · exact H2c316
  · exact H2c317
  · exact H2c318
  · exact H2c319
  · exact H2c320
  · exact H2c321
  · exact H2c322
  · exact H2c323
  · exact H2c324
  · exact H2c325
  · exact H2c326
  · exact H2c327
  · exact H2c328
  · exact H2c329
  · exact H2c330
  · exact H2c331
  · exact H2c332
  · exact H2c333
  · exact H2c334
  · exact H2c335
  · exact H2c336
  · exact H2c337
  · exact H2c338
  · exact H2c339
  · exact H2c340
  · exact H2c341
  · exact H2c342
  · exact H2c343
  · exact H2c344
  · exact H2c345
  · exact H2c346
  · exact H2c347
  · exact H2c348
  · exact H2c349
  · exact H2c350
  · exact H2c351
  · exact H2c352
  · exact H2c353
  · exact H2c354
  · exact H2c355
  · exact H2c356
  · exact H2c357
  · exact H2c358
  · exact H2c359
  · exact H2c360
  · exact H2c361
  · exact H2c362
  · exact H2c363
  · exact H2c364
  · exact H2c365
  · exact H2c366
  · exact H2c367
  · exact H2c368
  · exact H2c369
  · exact H2c370
  · exact H2c371
  · exact H2c372
  · exact H2c373
  · exact H2c374
  · exact H2c375
  · exact H2c376
  · exact H2c377
  · exact H2c378
  · exact H2c379
  · exact H2c380
  · exact H2c381
  · exact H2c382
  · exact H2c383
  · exact H2c384
  · exact H2c385
  · exact H2c386
  · exact H2c387
  · exact H2c388
  · exact H2c389
  · exact H2c390
  · exact H2c391
  · exact H2c392
  · exact H2c393
  · exact H2c394
  · exact H2c395
  · exact H2c396
  · exact H2c397
  · exact H2c398
  · exact H2c399
  · exact H2c400
  · exact H2c401
  · exact H2c402
  · exact H2c403
  · exact H2c404
  · exact H2c405
  · exact H2c406
  · exact H2c407
  · exact H2c408
  · exact H2c409
  · exact H2c410
  · exact H2c411
  · exact H2c412
  · exact H2c413
  · exact H2c414
  · exact H2c415
  · exact H2c416
  · exact H2c417
  · exact H2c418
  · exact H2c419
  · exact H2c420
  · exact H2c421
  · exact H2c422
  · exact H2c423
  · exact H2c424
  · exact H2c425
  · exact H2c426
  · exact H2c427
  · exact H2c428
  · exact H2c429
  · exact H2c430
  · exact H2c431
  · exact H2c432
  · exact H2c433
  · exact H2c434
  · exact H2c435
  · exact H2c436
  · exact H2c437
  · exact H2c438
  · exact H2c439
  · exact H2c440
  · exact H2c441
  · exact H2c442
  · exact H2c443
  · exact H2c444
  · exact H2c445
  · exact H2c446
  · exact H2c447
  · exact H2c448
  · exact H2c449
  · exact H2c450
  · exact H2c451
  · exact H2c452
  · exact H2c453
  · exact H2c454
  · exact H2c455
  · exact H2c456
  · exact H2c457
  · exact H2c458
  · exact H2c459
  · exact H2c460
  · exact H2c461
  · exact H2c462
  · exact H2c463
  · exact H2c464
  · exact H2c465
  · exact H2c466
  · exact H2c467
  · exact H2c468
  · exact H2c469
  · exact H2c470
  · exact H2c471
  · exact H2c472
  · exact H2c473
  · exact H2c474
  · exact H2c475
  · exact H2c476
  · exact H2c477
  · exact H2c478
  · exact H2c479
  · exact H2c480
  · exact H2c481
  · exact H2c482
  · exact H2c483
  · exact H2c484
  · exact H2c485
  · exact H2c486
  · exact H2c487
  · exact H2c488
  · exact H2c489
  · exact H2c490
  · exact H2c491
  · exact H2c492
  · exact H2c493
  · exact H2c494
  · exact H2c495
  · exact H2c496
  · exact H2c497
  · exact H2c498
  · exact H2c499
  · exact H2c500
  · exact H2c501
  · exact H2c502
  · exact H2c503
  · exact H2c504
  · exact H2c505
  · exact H2c506
  · exact H2c507
  · exact H2c508
  · exact H2c509
  · exact H2c510
  · exact H2c511
  · exact H2c512
  · exact H2c513
  · exact H2c514
  · exact H2c515
  · exact H2c516
  · exact H2c517
  · exact H2c518
  · exact H2c519
  · exact H2c520
  · exact H2c521
  · exact H2c522
  · exact H2c523
  · exact H2c524
  · exact H2c525
  · exact H2c526
  · exact H2c527
  · exact H2c528
  · exact H2c529
  · exact H2c530
  · exact H2c531
  · exact H2c532
  · exact H2c533
  · exact H2c534
  · exact H2c535
  · exact H2c536
  · exact H2c537
  · exact H2c538
  · exact H2c539
  · exact H2c540
  · exact H2c541
  · exact H2c542
  · exact H2c543
  · exact H2c544
  · exact H2c545
  · exact H2c546
  · exact H2c547
  · exact H2c548
  · exact H2c549
  · exact H2c550
  · exact H2c551
  · exact H2c552
  · exact H2c553
  · exact H2c554
  · exact H2c555
  · exact H2c556
  · exact H2c557
  · exact H2c558
  · exact H2c559
  · exact H2c560
  · exact H2c561
  · exact H2c562
  · exact H2c563
  · exact H2c564
  · exact H2c565
  · exact H2c566
  · exact H2c567
  · exact H2c568
  · exact H2c569
  · exact H2c570
  · exact H2c571
  · exact H2c572
  · exact H2c573
  · exact H2c574
  · exact H2c575
  · exact H2c576
  · exact H2c577
  · exact H2c578
  · exact H2c579
  · exact H2c580
  · exact H2c581
  · exact H2c582
  · exact H2c583
  · exact H2c584
  · exact H2c585
  · exact H2c586
  · exact H2c587
  · exact H2c588
  · exact H2c589
  · exact H2c590
  · exact H2c591
  · exact H2c592
  · exact H2c593
  · exact H2c594
  · exact H2c595
  · exact H2c596
  · exact H2c597
  · exact H2c598
  · exact H2c599
  · exact H2c600
  · exact H2c601
  · exact H2c602
  · exact H2c603
  · exact H2c604
  · exact H2c605
  · exact H2c606
  · exact H2c607
  · exact H2c608
  · exact H2c609
  · exact H2c610
  · exact H2c611
  · exact H2c612
  · exact H2c613
  · exact H2c614
  · exact H2c615
  · exact H2c616
  · exact H2c617
  · exact H2c618
  · exact H2c619
  · exact H2c620
  · exact H2c621
  · exact H2c622
  · exact H2c623
  · exact H2c624
  · exact H2c625
  · exact H2c626
  · exact H2c627
  · exact H2c628
  · exact H2c629
  · exact H2c630
  · exact H2c631
  · exact H2c632
  · exact H2c633
  · exact H2c634
  · exact H2c635
  · exact H2c636
  · exact H2c637
  · exact H2c638
  · exact H2c639
  · exact H2c640
  · exact H2c641
  · exact H2c642
  · exact H2c643
  · exact H2c644
  · exact H2c645
  · exact H2c646
  · exact H2c647
  · exact H2c648
  · exact H2c649
  · exact H2c650
  · exact H2c651
  · exact H2c652
  · exact H2c653
  · exact H2c654
  · exact H2c655
  · exact H2c656
  · exact H2c657
  · exact H2c658
  · exact H2c659
  · exact H2c660
  · exact H2c661
  · exact H2c662
  · exact H2c663
  · exact H2c664
  · exact H2c665
  · exact H2c666
  · exact H2c667
  · exact H2c668
  · exact H2c669
  · exact H2c670
  · exact H2c671
  · exact H2c672
  · exact H2c673
  · exact H2c674
  · exact H2c675
  · exact H2c676
  · exact H2c677
  · exact H2c678
  · exact H2c679
  · exact H2c680
  · exact H2c681
  · exact H2c682
  · exact H2c683
  · exact H2c684
  · exact H2c685
  · exact H2c686
  · exact H2c687
  · exact H2c688
  · exact H2c689
  · exact H2c690
  · exact H2c691
  · exact H2c692
  · exact H2c693
  · exact H2c694
  · exact H2c695
  · exact H2c696
  · exact H2c697
  · exact H2c698
  · exact H2c699
  · exact H2c700
  · exact H2c701
  · exact H2c702
  · exact H2c703
  · exact H2c704
  · exact H2c705
  · exact H2c706
  · exact H2c707
  · exact H2c708
  · exact H2c709
  · exact H2c710
  · exact H2c711
  · exact H2c712
  · exact H2c713
  · exact H2c714
  · exact H2c715
  · exact H2c716
  · exact H2c717
  · exact H2c718
  · exact H2c719
  · exact H2c720
  · exact H2c721
  · exact H2c722
  · exact H2c723
  · exact H2c724
  · exact H2c725
  · exact H2c726
  · exact H2c727
  · exact H2c728
  · exact H2c729
  · exact H2c730
  · exact H2c731
  · exact H2c732
  · exact H2c733
  · exact H2c734
  · exact H2c735
  · exact H2c736
  · exact H2c737
  · exact H2c738
  · exact H2c739
  · exact H2c740
  · exact H2c741
  · exact H2c742
  · exact H2c743
  · exact H2c744
  · exact H2c745
  · exact H2c746
  · exact H2c747
  · exact H2c748
  · exact H2c749
  · exact H2c750
  · exact H2c751
  · exact H2c752
  · exact H2c753
  · exact H2c754
  · exact H2c755
  · exact H2c756
  · exact H2c757
  · exact H2c758
  · exact H2c759
  · exact H2c760
  · exact H2c761
  · exact H2c762
  · exact H2c763
  · exact H2c764
  · exact H2c765
  · exact H2c766
  · exact H2c767
  · exact H2c768
  · exact H2c769
  · exact H2c770
  · exact H2c771
  · exact H2c772
  · exact H2c773
  · exact H2c774
  · exact H2c775
  · exact H2c776
  · exact H2c777
  · exact H2c778
  · exact H2c779
  · exact H2c780
  · exact H2c781
  · exact H2c782
  · exact H2c783
  · exact H2c784
  · exact H2c785
  · exact H2c786
  · exact H2c787
  · exact H2c788
  · exact H2c789
  · exact H2c790
  · exact H2c791
  · exact H2c792
  · exact H2c793
  · exact H2c794
  · exact H2c795
  · exact H2c796
  · exact H2c797
  · exact H2c798
  · exact H2c799
  · exact H2c800
  · exact H2c801
  · exact H2c802
  · exact H2c803
  · exact H2c804
  · exact H2c805
  · exact H2c806
  · exact H2c807
  · exact H2c808
  · exact H2c809
  · exact H2c810
  · exact H2c811
  · exact H2c812
  · exact H2c813
  · exact H2c814
  · exact H2c815
  · exact H2c816
  · exact H2c817
  · exact H2c818
  · exact H2c819
  · exact H2c820
  · exact H2c821
  · exact H2c822
  · exact H2c823
  · exact H2c824
  · exact H2c825
  · exact H2c826
  · exact H2c827
  · exact H2c828
  · exact H2c829
  · exact H2c830
  · exact H2c831
  · exact H2c832
  · exact H2c833
  · exact H2c834
  · exact H2c835
  · exact H2c836
  · exact H2c837
  · exact H2c838
  · exact H2c839
  · exact H2c840
  · exact H2c841
  · exact H2c842
  · exact H2c843
  · exact H2c844
  · exact H2c845
  · exact H2c846
  · exact H2c847
  · exact H2c848
  · exact H2c849
  · exact H2c850
  · exact H2c851
  · exact H2c852
  · exact H2c853
  · exact H2c854
  · exact H2c855
  · exact H2c856
  · exact H2c857
  · exact H2c858
  · exact H2c859
  · exact H2c860
  · exact H2c861
  · exact H2c862
  · exact H2c863
  · exact H2c864
  · exact H2c865
  · exact H2c866
  · exact H2c867
  · exact H2c868
  · exact H2c869
  · exact H2c870
  · exact H2c871
  · exact H2c872
  · exact H2c873
  · exact H2c874
  · exact H2c875
  · exact H2c876
  · exact H2c877
  · exact H2c878
  · exact H2c879
  · exact H2c880
  · exact H2c881
  · exact H2c882
  · exact H2c883
  · exact H2c884
  · exact H2c885
  · exact H2c886
  · exact H2c887
  · exact H2c888
  · exact H2c889
  · exact H2c890
  · exact H2c891
  · exact H2c892
  · exact H2c893
  · exact H2c894
  · exact H2c895
  · exact H2c896
  · exact H2c897
  · exact H2c898
  · exact H2c899
  · exact H2c900
  · exact H2c901
  · exact H2c902
  · exact H2c903
  · exact H2c904
  · exact H2c905
  · exact H2c906
  · exact H2c907
  · exact H2c908
  · exact H2c909
  · exact H2c910
  · exact H2c911
  · exact H2c912
  · exact H2c913
  · exact H2c914
  · exact H2c915
  · exact H2c916
  · exact H2c917
  · exact H2c918
  · exact H2c919
  · exact H2c920
  · exact H2c921
  · exact H2c922
  · exact H2c923
  · exact H2c924
  · exact H2c925
  · exact H2c926
  · exact H2c927
  · exact H2c928
  · exact H2c929
  · exact H2c930
  · exact H2c931
  · exact H2c932
  · exact H2c933
  · exact H2c934
  · exact H2c935
  · exact H2c936
  · exact H2c937
  · exact H2c938
  · exact H2c939
  · exact H2c940
  · exact H2c941
  · exact H2c942
  · exact H2c943
  · exact H2c944
  · exact H2c945
  · exact H2c946
  · exact H2c947
  · exact H2c948
  · exact H2c949
  · exact H2c950
  · exact H2c951
  · exact H2c952
  · exact H2c953
  · exact H2c954
  · exact H2c955
  · exact H2c956
  · exact H2c957
  · exact H2c958
  · exact H2c959
  · exact H2c960
  · exact H2c961
  · exact H2c962
  · exact H2c963
  · exact H2c964
  · exact H2c965
  · exact H2c966
  · exact H2c967
  · exact H2c968
  · exact H2c969
  · exact H2c970
  · exact H2c971
  · exact H2c972
  · exact H2c973
  · exact H2c974
  · exact H2c975
  · exact H2c976
  · exact H2c977
  · exact H2c978
  · exact H2c979
  · exact H2c980
  · exact H2c981
  · exact H2c982
  · exact H2c983
  · exact H2c984
  · exact H2c985
  · exact H2c986
  · exact H2c987
  · exact H2c988
  · exact H2c989
  · exact H2c990
  · exact H2c991
  · exact H2c992
  · exact H2c993
  · exact H2c994
  · exact H2c995
  · exact H2c996
  · exact H2c997
  · exact H2c998
  · exact H2c999
  · exact H2c1000

/-- Close bracketing primes at square boundaries, for k beyond the verified range. -/
def H1 : Prop :=
  ∀ k : ℕ, 1000 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

/-- Close bracketing primes at boundaries that are products of consecutive integers, beyond the verified range. -/
def H2 : Prop :=
  ∀ k : ℕ, 1000 < k →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257230.main := by
  intro h1 h2
  have h1full : ∀ k : ℕ, 12 ≤ k →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q - p < k := by
    intro k hk
    by_cases hK : k ≤ 1000
    · exact H1_range k hk hK
    · exact h1 k (by omega)
  have h2full : ∀ k : ℕ, 11 ≤ k →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q - p < k := by
    intro k hk
    by_cases hK : k ≤ 1000
    · exact H2_range k hk hK
    · exact h2 k (by omega)
  have hpos (n : ℕ) (hn : 30 < n) : 0 < a n := by
    have hn1 : 1 ≤ n := by omega
    let p := prime n
    let q := prime (n+1)
    have hpq : p < q := next_prime_gt hn1
    have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hq : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have h127 : 127 ≤ p := by
      change 127 ≤ Nat.nth Nat.Prime (n-1)
      have htable : Nat.nth Nat.Prime 30 = 127 := by
        exact nth_prime_initial (by norm_num : (30 : ℕ) ≤ 30)
      rw [← htable]
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    let k := q.sqrt
    have hk : 11 ≤ k := Nat.le_sqrt'.mpr (by norm_num; omega)
    have hkL : k^2 < q := by
      apply (Nat.sqrt_le' q).lt_of_ne
      intro he
      exact (Nat.Prime.not_prime_pow (by norm_num : 2 ≤ 2)) (he.symm ▸ hq)
    have hkR : q < (k+1)^2 := Nat.lt_succ_sqrt' q
    have hmid : k*(k+1) = k^2 + k := by ring
    have hnext : (k+1)^2 = k*(k+1) + k + 1 := by ring
    have hnp : ¬ (k*(k+1)).Prime := Nat.not_prime_mul (by omega) (by omega)
    apply a_positive_of_gap hn1
    change q - p < k
    by_cases hpL : p < k^2
    · have hk12 : 12 ≤ k := by
        by_contra! h
        have h11 : k = 11 := by omega
        rw [h11] at hpL
        norm_num at hpL
        omega
      obtain ⟨a, b, ha, hb, haL, hbR, hgap⟩ := h1full k hk12
      exact (gap_le_of_bracket hn1 hpL hkL ha hb haL hbR).trans_lt hgap
    · have hpL' : k^2 < p := by
        apply (le_of_not_gt hpL).lt_of_ne
        intro he
        exact (Nat.Prime.not_prime_pow (by norm_num : 2 ≤ 2)) (he.symm ▸ hp)
      by_cases hqL : q ≤ k*(k+1)
      · omega
      · have hqR : k*(k+1) < q := by omega
        by_cases hpM : p < k*(k+1)
        · obtain ⟨a, b, ha, hb, haL, hbR, hgap⟩ := h2full k hk
          exact (gap_le_of_bracket hn1 hpM hqR ha hb haL hbR).trans_lt hgap
        · have hpM' : k*(k+1) < p := by
            apply (le_of_not_gt hpM).lt_of_ne
            intro he
            exact hnp (he.symm ▸ hp)
          omega
  refine ⟨hpos, fun n hn => ?_⟩
  by_cases h30 : n ≤ 30
  · exact initial_signs hn h30
  · have h := hpos n (by omega)
    omega


end OMA.R_oeis_a257230_R2
