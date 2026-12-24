import OMAStatements.S_oeis_a247342
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Reduction oeis-a247342.R1 of A247342: for every n there exists k >= 1 such that the odd part
-- of the decimal concatenation of k threes followed by 2^n is prime.
-- Credit: @vmancier
-- Proves that for n >= 2, the decimal digit count d of 2^n satisfies d < n, so the exact odd part
-- equals ((10^k - 1)/3) * 5^d + 2^(n - d) (with 2^d completely stripped). Eliminates n = 0..18
-- explicitly with minimal k witnesses and splits the remaining simplified condition into
-- H1 (19 <= n <= 100) and H2 (100 < n).

namespace OMA.R_oeis_a247342_R1

open OMA.S_oeis_a247342

/-- Simplified odd-part primality criterion for 19 <= n <= 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 19 ≤ n → n ≤ 100 →
    ∃ k : ℕ, 1 ≤ k ∧
      ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime

/-- Simplified odd-part primality criterion for n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ k : ℕ, 1 ≤ k ∧
      ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime

section Helpers

private theorem three_dvd_ten_pow_sub_one (k : ℕ) : 3 ∣ 10 ^ k - 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    have heq : 10 ^ (k + 1) - 1 = 10 * (10 ^ k - 1) + 9 := by
      rw [pow_succ']
      omega
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih 10) (by decide)

private theorem repunit_three_odd {k : ℕ} (hk : 1 ≤ k) : ((10 ^ k - 1) / 3) % 2 = 1 := by
  have hdvd : 3 ∣ 10 ^ k - 1 := three_dvd_ten_pow_sub_one k
  have hmul : 3 * ((10 ^ k - 1) / 3) = 10 ^ k - 1 := Nat.mul_div_cancel' hdvd
  have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
  have heven : 2 ∣ 10 ^ k := by
    have : 2 ∣ 10 := by decide
    exact this.trans (dvd_pow_self 10 (by omega))
  obtain ⟨t, ht⟩ := heven
  omega

private theorem two_pow_lt_ten_pow_pred {n : ℕ} (hn : 2 ≤ n) : 2 ^ n < 10 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, pow_succ', pow_succ']
    omega

private theorem digits_len_lt {n : ℕ} (hn : 2 ≤ n) : (Nat.digits 10 (2 ^ n)).length < n := by
  have hne : 2 ^ n ≠ 0 := by positivity
  rw [Nat.length_digits 10 (2 ^ n) (by decide) hne]
  have hlog : Nat.log 10 (2 ^ n) < n - 1 :=
    Nat.log_lt_of_lt_pow hne (two_pow_lt_ten_pow_pred hn)
  omega

private theorem oddPart_mul_pow_two {d m : ℕ} (hm : m % 2 = 1) :
    oddPart (2 ^ d * m) = m := by
  unfold oddPart
  have hm0 : m ≠ 0 := by omega
  have h2d0 : 2 ^ d ≠ 0 := by positivity
  have hndvd : ¬ 2 ∣ m := by omega
  have hfac : (2 ^ d * m).factorization 2 = d := by
    rw [Nat.factorization_mul h2d0 hm0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  rw [hfac]
  exact Nat.mul_div_cancel_left m (by positivity)

private theorem five_pow_mod_two (d : ℕ) : 5 ^ d % 2 = 1 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ']
    omega

private theorem oddPart_concat_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    oddPart (concat k n) =
      (10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length) := by
  set d := (Nat.digits 10 (2 ^ n)).length
  have hd_lt : d < n := digits_len_lt hn
  have h10 : 10 ^ d = 2 ^ d * 5 ^ d := by
    rw [show (10 : ℕ) = 2 * 5 by rfl, mul_pow]
  have h2 : 2 ^ n = 2 ^ d * 2 ^ (n - d) := by
    rw [← pow_add, show d + (n - d) = n by omega]
  have hfact : concat k n = 2 ^ d * ((10 ^ k - 1) / 3 * 5 ^ d + 2 ^ (n - d)) := by
    unfold concat
    rw [show (Nat.digits 10 (2 ^ n)).length = d by rfl, h10, h2]
    ring
  rw [hfact]
  refine oddPart_mul_pow_two ?_
  have hodd1 := repunit_three_odd hk
  have hodd2 := five_pow_mod_two d
  have hev : 2 ∣ 2 ^ (n - d) := dvd_pow_self 2 (by omega)
  obtain ⟨t, ht⟩ := hev
  rw [Nat.add_mod, Nat.mul_mod, hodd1, hodd2, ht]
  omega

private theorem witness_ge_two {n k d : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hd : (Nat.digits 10 (2 ^ n)).length = d)
    (hp : ((10 ^ k - 1) / 3 * 5 ^ d + 2 ^ (n - d)).Prime) :
    ∃ k' : ℕ, 1 ≤ k' ∧ (oddPart (concat k' n)).Prime := by
  refine ⟨k, hk, ?_⟩
  rw [oddPart_concat_eq hn hk, hd]
  exact hp

private theorem small_cases (n : ℕ) (h18 : n ≤ 18) :
    ∃ k : ℕ, 1 ≤ k ∧ (oddPart (concat k n)).Prime := by
  interval_cases n
  · refine ⟨1, by decide, ?_⟩
    have hlen : (Nat.digits 10 (2 ^ 0)).length = 1 := by decide
    have hval : concat 1 0 = 2 ^ 0 * 31 := by unfold concat; rw [hlen]; norm_num
    rw [hval, oddPart_mul_pow_two (by decide)]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hlen : (Nat.digits 10 (2 ^ 1)).length = 1 := by decide
    have hval : concat 2 1 = 2 ^ 2 * 83 := by unfold concat; rw [hlen]; norm_num
    rw [hval, oddPart_mul_pow_two (by decide)]
    norm_num
  · exact witness_ge_two (k := 1) (d := 1) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 1) (d := 1) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 1) (d := 2) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 1) (d := 2) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 4) (d := 2) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 3) (d := 3) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 2) (d := 3) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 1) (d := 3) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 3) (d := 4) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 1) (d := 4) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 1) (d := 4) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 6) (d := 4) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 1) (d := 5) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 1) (d := 5) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 1) (d := 5) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 3) (d := 6) (by decide) (by decide) (by decide) (by norm_num)
  · exact witness_ge_two (k := 1) (d := 6) (by decide) (by decide) (by decide) (by norm_num)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247342.main := by
  intro h1 h2 n
  by_cases h18 : n ≤ 18
  · exact small_cases n h18
  by_cases h100 : n ≤ 100
  · obtain ⟨k, hk, hp⟩ := h1 n (by omega) h100
    exact ⟨k, hk, by rw [oddPart_concat_eq (by omega) hk]; exact hp⟩
  · obtain ⟨k, hk, hp⟩ := h2 n (by omega)
    exact ⟨k, hk, by rw [oddPart_concat_eq (by omega) hk]; exact hp⟩

end OMA.R_oeis_a247342_R1
