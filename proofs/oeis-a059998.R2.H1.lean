import OMAReductions.R_oeis_a059998_R2
import Mathlib

/-!
# Proof of oeis-a059998.R2.H1

Proves ternary Goldbach `∃ p q r, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n` for `6 ≤ n ≤ 18005`:
for even `n` we take `p = 2` and reduce to binary Goldbach for `n - 2 = 2 * k`, while for odd `n`
we take `p = 3` and reduce to `n - 3 = 2 * k` (`2 ≤ k ≤ 9002`). Binary Goldbach for `2 ≤ k ≤ 9002`
is certified across 9 allocation-free kernel checks using sound trial division up to `131`
(`137^2 > 18005`) and the 32 minimal witness primes `q ≤ 173`.
-/

namespace OEIS_A059998_H1

private def smallPrimes131 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131]

private def isPrime18k (m : ℕ) : Bool :=
  1 < m && smallPrimes131.all (fun d => m == d || m % d != 0)

private lemma small_prime_mem : ∀ d : ℕ, d ≤ 136 → d.Prime → d ∈ smallPrimes131 := by
  decide +kernel

private lemma isPrime18k_sound (m : ℕ) (hm : m ≤ 18005) (h : isPrime18k m = true) : m.Prime := by
  simp only [isPrime18k, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨hm1, hdvd⟩
  by_contra hnp
  let d := m.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ m := Nat.minFac_dvd m
  have hd_sq : d * d ≤ m := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hd136 : d ≤ 136 := by
    by_contra h137
    rw [not_le] at h137
    nlinarith
  have hd_mem : d ∈ smallPrimes131 := small_prime_mem d hd136 hd_prime
  rcases hdvd d hd_mem with heq | hmod
  · exact hnp (heq ▸ hd_prime)
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def goodQs : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    103, 109, 127, 139, 151, 157, 173]

private lemma goodQs_prime : goodQs.all isPrime18k = true := by
  decide +kernel

private def checkEven (k : ℕ) : Bool :=
  goodQs.any (fun q => decide (q ≤ k) && isPrime18k (2 * k - q))

private def checkLoop : ℕ → ℕ → Bool
  | _, 0 => true
  | k, len + 1 => checkEven k && checkLoop (k + 1) len

private lemma checkLoop_sound : ∀ len start k : ℕ,
    checkLoop start len = true → start ≤ k → k < start + len → checkEven k = true
  | 0, _, _, _, hlo, hhi => by omega
  | len + 1, start, k, h, hlo, hhi => by
    simp only [checkLoop, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact checkLoop_sound len (start + 1) k h.2 (by omega) (by omega)

private lemma chk0 : checkLoop 2 1000 = true := by decide +kernel
private lemma chk1 : checkLoop 1002 1000 = true := by decide +kernel
private lemma chk2 : checkLoop 2002 1000 = true := by decide +kernel
private lemma chk3 : checkLoop 3002 1000 = true := by decide +kernel
private lemma chk4 : checkLoop 4002 1000 = true := by decide +kernel
private lemma chk5 : checkLoop 5002 1000 = true := by decide +kernel
private lemma chk6 : checkLoop 6002 1000 = true := by decide +kernel
private lemma chk7 : checkLoop 7002 1000 = true := by decide +kernel
private lemma chk8 : checkLoop 8002 1001 = true := by decide +kernel

private lemma goldbach_of_checkLoop (start len k : ℕ) (hchk : checkLoop start len = true)
    (hlo : start ≤ k) (hhi : k < start + len) (hbound : 2 * k ≤ 18005) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 2 * k := by
  have hev := checkLoop_sound len start k hchk hlo hhi
  rw [checkEven, List.any_eq_true] at hev
  rcases hev with ⟨q, hq_mem, hq_ok⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq_ok
  have hqp : isPrime18k q = true := (List.all_eq_true.mp goodQs_prime) q hq_mem
  exact ⟨q, 2 * k - q, isPrime18k_sound q (by omega) hqp,
    isPrime18k_sound (2 * k - q) (by omega) hq_ok.2, by omega⟩

private lemma goldbach_2_9002 (k : ℕ) (hk2 : 2 ≤ k) (hk9002 : k ≤ 9002) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 2 * k := by
  have hb : 2 * k ≤ 18005 := by omega
  by_cases h0 : k < 1002
  · exact goldbach_of_checkLoop 2 1000 k chk0 hk2 h0 hb
  · by_cases h1 : k < 2002
    · exact goldbach_of_checkLoop 1002 1000 k chk1 (by omega) h1 hb
    · by_cases h2 : k < 3002
      · exact goldbach_of_checkLoop 2002 1000 k chk2 (by omega) h2 hb
      · by_cases h3 : k < 4002
        · exact goldbach_of_checkLoop 3002 1000 k chk3 (by omega) h3 hb
        · by_cases h4 : k < 5002
          · exact goldbach_of_checkLoop 4002 1000 k chk4 (by omega) h4 hb
          · by_cases h5 : k < 6002
            · exact goldbach_of_checkLoop 5002 1000 k chk5 (by omega) h5 hb
            · by_cases h6 : k < 7002
              · exact goldbach_of_checkLoop 6002 1000 k chk6 (by omega) h6 hb
              · by_cases h7 : k < 8002
                · exact goldbach_of_checkLoop 7002 1000 k chk7 (by omega) h7 hb
                · exact goldbach_of_checkLoop 8002 1001 k chk8 (by omega) (by omega) hb

end OEIS_A059998_H1

theorem OMA.solution : OMA.R_oeis_a059998_R2.H1 := by
  intro n hn5 hn18005
  rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
  · obtain ⟨q, r, hq, hr, hsum⟩ :=
      OEIS_A059998_H1.goldbach_2_9002 ((n - 2) / 2) (by omega) (by omega)
    exact ⟨2, q, r, Nat.prime_two, hq, hr, by omega⟩
  · obtain ⟨q, r, hq, hr, hsum⟩ :=
      OEIS_A059998_H1.goldbach_2_9002 ((n - 3) / 2) (by omega) (by omega)
    exact ⟨3, q, r, Nat.prime_three, hq, hr, by omega⟩
