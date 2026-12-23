import OMAStatements.S_oeis_a364615

-- Reduction oeis-a364615.R1 of A364615: Numbers k such that the average of the decimal digits of 2^k is closer to 9/2 (the expected average for random digits) than for an
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Notation: `S_k` is the digit sum and `L_k` the number of digits of `2^k`, and `D_k = 2 S_k - 9 L_k`.
Then `avg k - 9/2 = D_k / (2 L_k)`.

`main` proves the following.
* `D_k ≠ 0` (`D_ne_zero`): `S_k ≡ 2^k (mod 9)`, so `3 ∤ S_k`.
* The parity part of the conjecture is automatic (`odd_of_plus`, `even_of_minus`). `D_k = 1`
  gives `2^(k+1) ≡ 1 (mod 9)`, so `k ≡ 5 (mod 6)`. `D_k = -1` gives `k ≡ 2 (mod 6)`. The
  conjecture is therefore equivalent to `|D_k| = 1` at every record `k > 1`.
* The window lemma (`abs_D_eq_one`). Suppose `j < k ≤ 2 j` and `|D_j| = 1`. Then
  `L_k ≤ 2 L_j` (`len_le`), so `|avg j - 9/2| = 1/(2 L_j) ≤ 1/L_k`. A record `k` then cannot
  have `|D_k| ≥ 2`.
* The records `2 ≤ k ≤ 8` directly (`small`). Only `k = 2, 8` are records there, and
  `k = 3, ..., 7` lose to `j = 2`.

What remains is that every `k ≥ 9` has such a window witness `j`. `H1` asks for this for
`k ≤ 1000`, a finite check: it holds, and the first failures below `20000` are
`k = 2, 5, 6, 7, 8`. `H2` asks for it for `k > 1000`. `H2` is a statement about digit sums of
powers of `2` falling at the mean in every dyadic window. It is open. Heuristically
`[k/2, k)` contains about `0.2 √k` such `j`; the actual counts are 8 at `k = 1000` and 25 at
`k = 20000`.
-/

namespace OMA.R_oeis_a364615_R1

open OMA.S_oeis_a364615

/-- Finite part: for `9 ≤ k ≤ 1000` some `j` with `j < k ≤ 2 j` has
`2 * digitsum(2^j) - 9 * numberofdigits(2^j) = ±1`. -/
def H1 : Prop := ∀ k : ℕ, 9 ≤ k → k ≤ 1000 → ∃ j : ℕ, k ≤ 2 * j ∧ j < k ∧
    |2 * ((Nat.digits 10 (2 ^ j)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ j)).length| = 1

/-- Open part: the same for every `k > 1000`. -/
def H2 : Prop := ∀ k : ℕ, 1000 < k → ∃ j : ℕ, k ≤ 2 * j ∧ j < k ∧
    |2 * ((Nat.digits 10 (2 ^ j)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ j)).length| = 1

/-- `2^k` has at least one digit. -/
lemma len_pos (k : ℕ) : 0 < (Nat.digits 10 (2 ^ k)).length := by
  rw [Nat.length_digits 10 _ (by norm_num) (by positivity)]
  omega

/-- `avg k - 9/2 = D_k / (2 L_k)`. -/
lemma avg_sub (k : ℕ) : avg k - 9 / 2 =
    ((2 * ((Nat.digits 10 (2 ^ k)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ k)).length : ℤ) : ℚ) /
      (2 * ((Nat.digits 10 (2 ^ k)).length : ℚ)) := by
  have h := len_pos k
  unfold avg
  generalize (Nat.digits 10 (2 ^ k)).sum = S
  generalize (Nat.digits 10 (2 ^ k)).length = L at h ⊢
  have hL : (L : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- `k ≤ 2 j` gives `L_k ≤ 2 L_j`. -/
lemma len_le {j k : ℕ} (h : k ≤ 2 * j) :
    (Nat.digits 10 (2 ^ k)).length ≤ 2 * (Nat.digits 10 (2 ^ j)).length := by
  rw [Nat.length_digits 10 _ (by norm_num) (by positivity),
    Nat.length_digits 10 _ (by norm_num) (by positivity)]
  have h1 : 10 ^ Nat.log 10 (2 ^ k) ≤ 2 ^ k := Nat.pow_log_le_self 10 (by positivity)
  have h2 : 2 ^ j < 10 ^ (Nat.log 10 (2 ^ j) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : 2 ^ k ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) h
  have h4 : 2 ^ (2 * j) < 10 ^ (2 * (Nat.log 10 (2 ^ j) + 1)) := by
    rw [pow_mul', pow_mul']
    exact Nat.pow_lt_pow_left h2 (by norm_num)
  have h5 : Nat.log 10 (2 ^ k) < 2 * (Nat.log 10 (2 ^ j) + 1) :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h1 (lt_of_le_of_lt h3 h4))
  omega

/-- The digit sum is `2^k` modulo `9`. -/
lemma sum_mod (k : ℕ) : (Nat.digits 10 (2 ^ k)).sum % 9 = 2 ^ k % 9 :=
  (Nat.modEq_nine_digits_sum (2 ^ k)).symm

/-- `2^k mod 9` has period `6`. -/
lemma two_pow_mod (k : ℕ) : 2 ^ k % 9 = 2 ^ (k % 6) % 9 := by
  conv_lhs => rw [← Nat.div_add_mod k 6, pow_add, pow_mul]
  have h : (2 ^ 6) ^ (k / 6) % 9 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [Nat.mul_mod, h, one_mul, Nat.mod_mod]

/-- `D_k ≠ 0`, since the digit sum is not divisible by `3`. -/
lemma D_ne_zero (k : ℕ) :
    2 * ((Nat.digits 10 (2 ^ k)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ k)).length ≠ 0 := by
  intro h
  have hS := sum_mod k
  have h3 : ¬ 3 ∣ 2 ^ k := fun h3 => by
    have := Nat.prime_three.dvd_of_dvd_pow h3
    omega
  have h1 : 2 * (Nat.digits 10 (2 ^ k)).sum = 9 * (Nat.digits 10 (2 ^ k)).length := by omega
  omega

/-- `D_k = 1` forces `k ≡ 5 (mod 6)`, so `k` is odd. -/
lemma odd_of_plus {k : ℕ}
    (h : 2 * (Nat.digits 10 (2 ^ k)).sum = 9 * (Nat.digits 10 (2 ^ k)).length + 1) : Odd k := by
  have hS := sum_mod k
  have h1 : 2 * (2 ^ k % 9) % 9 = 1 := by omega
  rw [two_pow_mod] at h1
  have hr : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rw [Nat.odd_iff]
  interval_cases hk : k % 6 <;> norm_num at h1 <;> omega

/-- `D_k = -1` forces `k ≡ 2 (mod 6)`, so `k` is even. -/
lemma even_of_minus {k : ℕ}
    (h : 2 * (Nat.digits 10 (2 ^ k)).sum + 1 = 9 * (Nat.digits 10 (2 ^ k)).length) :
    ¬ Odd k := by
  have hS := sum_mod k
  have h1 : 2 * (2 ^ k % 9) % 9 = 8 := by omega
  rw [two_pow_mod] at h1
  have hr : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rw [Nat.not_odd_iff]
  interval_cases hk : k % 6 <;> norm_num at h1 <;> omega

/-- The window lemma: a record `k` with a witness `j` (`j < k ≤ 2 j`, `|D_j| = 1`) has
`|D_k| = 1`. -/
lemma abs_D_eq_one {j k : ℕ} (hk : IsTerm k) (hjk : j < k) (h2j : k ≤ 2 * j)
    (hj : |2 * ((Nat.digits 10 (2 ^ j)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ j)).length| = 1) :
    |2 * ((Nat.digits 10 (2 ^ k)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ k)).length| = 1 := by
  have hne := D_ne_zero k
  have hLk := len_pos k
  have hLj := len_pos j
  have hle := len_le h2j
  set Dk : ℤ := 2 * ((Nat.digits 10 (2 ^ k)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ k)).length
    with hDk
  set Dj : ℤ := 2 * ((Nat.digits 10 (2 ^ j)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ j)).length
    with hDj
  set Lk := (Nat.digits 10 (2 ^ k)).length with hLkdef
  set Lj := (Nat.digits 10 (2 ^ j)).length with hLjdef
  by_contra hne1
  have h2 : (2 : ℤ) ≤ |Dk| := by
    have : 0 < |Dk| := abs_pos.mpr hne
    omega
  have hrec := hk j hjk
  rw [avg_sub, avg_sub, abs_div, abs_div] at hrec
  rw [← hDk, ← hDj] at hrec
  have hq2 : (2 : ℚ) ≤ |(Dk : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast h2
  have hq1 : |(Dj : ℚ)| = 1 := by
    rw [← Int.cast_abs, hj]
    simp
  have hLkq : (0 : ℚ) < Lk := by exact_mod_cast hLk
  have hLjq : (0 : ℚ) < Lj := by exact_mod_cast hLj
  have hleq : (Lk : ℚ) ≤ 2 * Lj := by exact_mod_cast hle
  rw [hq1, abs_of_pos (by positivity : (0 : ℚ) < 2 * Lk),
    abs_of_pos (by positivity : (0 : ℚ) < 2 * Lj),
    div_lt_div_iff₀ (by positivity) (by positivity)] at hrec
  nlinarith

/-- The cases `2 ≤ k ≤ 8`: the records there are `2` and `8`, and `3, ..., 7` lose to `2`. -/
lemma small {k : ℕ} (hk : IsTerm k) (h1 : 1 < k) (h9 : k < 9) :
    |2 * ((Nat.digits 10 (2 ^ k)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ k)).length| = 1 := by
  have h2 := hk 2
  interval_cases k
  · norm_num
  · have := h2 (by norm_num)
    norm_num [avg, abs_of_pos, abs_of_neg] at this
  · have := h2 (by norm_num)
    norm_num [avg, abs_of_pos, abs_of_neg] at this
  · have := h2 (by norm_num)
    norm_num [avg, abs_of_pos, abs_of_neg] at this
  · have := h2 (by norm_num)
    norm_num [avg, abs_of_pos, abs_of_neg] at this
  · have := h2 (by norm_num)
    norm_num [avg, abs_of_pos, abs_of_neg] at this
  · norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364615.main := by
  intro h1 h2 k hk hk1
  have hD : |2 * ((Nat.digits 10 (2 ^ k)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ k)).length| = 1 := by
    by_cases h9 : 9 ≤ k
    · have hw : ∃ j : ℕ, k ≤ 2 * j ∧ j < k ∧
          |2 * ((Nat.digits 10 (2 ^ j)).sum : ℤ) - 9 * (Nat.digits 10 (2 ^ j)).length| = 1 := by
        by_cases hk1000 : k ≤ 1000
        · exact h1 k h9 hk1000
        · exact h2 k (by omega)
      obtain ⟨j, hj2, hjk, hj⟩ := hw
      exact abs_D_eq_one hk hjk hj2 hj
    · exact small hk hk1 (by omega)
  rcases abs_eq (zero_le_one' ℤ) |>.mp hD with h | h
  · have hn : 2 * (Nat.digits 10 (2 ^ k)).sum = 9 * (Nat.digits 10 (2 ^ k)).length + 1 := by
      omega
    rw [if_pos (odd_of_plus hn)]
    have hq : (2 * (Nat.digits 10 (2 ^ k)).sum : ℚ) = 9 * (Nat.digits 10 (2 ^ k)).length + 1 := by
      exact_mod_cast hn
    linarith
  · have hn : 2 * (Nat.digits 10 (2 ^ k)).sum + 1 = 9 * (Nat.digits 10 (2 ^ k)).length := by
      omega
    rw [if_neg (even_of_minus hn)]
    have hq : (2 * (Nat.digits 10 (2 ^ k)).sum + 1 : ℚ) = 9 * (Nat.digits 10 (2 ^ k)).length := by
      exact_mod_cast hn
    linarith

end OMA.R_oeis_a364615_R1
