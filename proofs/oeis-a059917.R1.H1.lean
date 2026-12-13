import OMAReductions.R_oeis_a059917_R1
import Mathlib

/-!
Step oeis-a059917.R1.H1: `a n = (3 ^ 2 ^ n + 1) / 2` is not prime for `7 ≤ n ≤ 11`.

Each of these numbers has a small odd prime factor `q ≡ 1 (mod 2 ^ (n + 1))`:
`257 ∣ a 7`, `12289 ∣ a 8`, `134382593 ∣ a 9`, `59393 ∣ a 10`, `790529 ∣ a 11`.
To see `3 ^ 2 ^ n ≡ -1 (mod q)` without computing `3 ^ 2 ^ n`, square `n` times modulo `q`
(`pow_two_pow_mod`). Then `q ∣ 3 ^ 2 ^ n + 1 = 2 * a n`, so `q ∣ a n` as `q` is odd, and
`q < 3 ^ 128 / 2 ≤ a n`. So `a n` is not prime.
-/

namespace OMA.A059917R1H1Proof

/-- `b ^ 2 ^ n mod q` by `n` squarings modulo `q`. -/
theorem pow_two_pow_mod (b q n : ℕ) :
    b ^ 2 ^ n % q = (fun r => r ^ 2 % q)^[n] (b % q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, pow_succ, pow_mul, Nat.pow_mod]

theorem not_prime (n q : ℕ) (hn : 7 ≤ n) (hq2 : 2 ≤ q) (hq : q < 3 ^ 128 / 2)
    (hodd : q % 2 = 1) (hmod : (fun r => r ^ 2 % q)^[n] (3 % q) = q - 1) :
    ¬ (OMA.S_oeis_a059917.a n).Prime := by
  have h1 : 3 ^ 2 ^ n % q = q - 1 := by rw [pow_two_pow_mod, hmod]
  have hdm := Nat.div_add_mod (3 ^ 2 ^ n) q
  rw [h1] at hdm
  have hdvd : q ∣ 3 ^ 2 ^ n + 1 := by
    refine ⟨3 ^ 2 ^ n / q + 1, ?_⟩
    have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    calc 3 ^ 2 ^ n + 1 = q * (3 ^ 2 ^ n / q) + (q - 1 + 1) := by omega
      _ = q * (3 ^ 2 ^ n / q + 1) := by rw [hq1, mul_add, mul_one]
  have hodd3 : Odd (3 ^ 2 ^ n) := Odd.pow (by decide)
  have heven : Even (3 ^ 2 ^ n + 1) := hodd3.add_one
  have h2a : 2 * OMA.S_oeis_a059917.a n = 3 ^ 2 ^ n + 1 := by
    unfold OMA.S_oeis_a059917.a
    exact Nat.two_mul_div_two_of_even heven
  have hcop : Nat.Coprime q 2 := by
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hodd
  have hqa : q ∣ OMA.S_oeis_a059917.a n := by
    rw [← h2a] at hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd
  have hbig : 3 ^ 128 ≤ 3 ^ 2 ^ n := by
    apply Nat.pow_le_pow_right (by norm_num)
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hlt : q < OMA.S_oeis_a059917.a n := by
    unfold OMA.S_oeis_a059917.a
    calc q < 3 ^ 128 / 2 := hq
      _ ≤ 3 ^ 2 ^ n / 2 := Nat.div_le_div_right hbig
      _ ≤ (3 ^ 2 ^ n + 1) / 2 := Nat.div_le_div_right (by omega)
  exact Nat.not_prime_of_dvd_of_lt hqa hq2 hlt

end OMA.A059917R1H1Proof

theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := by
  intro n h6 h11
  interval_cases n
  · exact OMA.A059917R1H1Proof.not_prime 7 257 le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by decide)
  · exact OMA.A059917R1H1Proof.not_prime 8 12289 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide)
  · exact OMA.A059917R1H1Proof.not_prime 9 134382593 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide)
  · exact OMA.A059917R1H1Proof.not_prime 10 59393 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide)
  · exact OMA.A059917R1H1Proof.not_prime 11 790529 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide)
