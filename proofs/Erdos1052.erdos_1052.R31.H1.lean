import OMAReductions.R_Erdos1052_erdos_1052_R31
import Mathlib

/-!
# Step `Erdos1052.erdos_1052.R31.H1`

Seven-adic bookkeeping for `∏ p ∈ n.primeFactors, (1 + p ^ v_p(n)) = 2 n`.
* `2 ^ a mod 7 ∈ {1, 2, 4}`, so `7 ∤ 1 + 2 ^ a`; also `7 ∤ 1 + 7 ^ e`.
* Taking `v_7` of both sides gives `v_7(n) = ∑ v_7(1 + p ^ v_p(n))` over the primes other
  than `2` and `7`, whose terms vanish.
* `p ^ e ≡ -1 (mod 7)` forces `p` to be a non-residue `3, 5, 6` and `e` odd (period `6`).
* If `7 ∣ n` then some term is positive, which gives the donor prime.
-/

namespace OMAStepErdos1052R31H1

theorem two_pow_mod7 (a : ℕ) : 2 ^ a % 7 = 1 ∨ 2 ^ a % 7 = 2 ∨ 2 ^ a % 7 = 4 := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h] <;> norm_num

theorem not_dvd_two (a : ℕ) : ¬ 7 ∣ 1 + 2 ^ a := by
  have := two_pow_mod7 a
  omega

theorem not_dvd_seven (e : ℕ) : ¬ 7 ∣ 1 + 7 ^ e := by
  cases e with
  | zero => norm_num
  | succ e =>
    have : 7 ∣ 7 ^ (e + 1) := dvd_pow_self 7 (by omega)
    omega

theorem qr7 (p e : ℕ) (hp7 : ¬ 7 ∣ p) (h : 7 ∣ 1 + p ^ e) :
    (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) ∧ Odd e := by
  have h6 : p ^ 6 % 7 = 1 := by
    rw [Nat.pow_mod]
    have : p % 7 < 7 := Nat.mod_lt _ (by norm_num)
    have : p % 7 ≠ 0 := by omega
    generalize p % 7 = r at *
    interval_cases r <;> simp_all
  have key : p ^ e % 7 = (p % 7) ^ (e % 6) % 7 := by
    conv_lhs => rw [← Nat.div_add_mod e 6, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 6), h6,
      one_pow, Nat.one_mod, one_mul, Nat.mod_mod, Nat.pow_mod]
  have hc : (1 + (p % 7) ^ (e % 6) % 7) % 7 = 0 := by omega
  have hr : p % 7 < 7 := Nat.mod_lt _ (by norm_num)
  have hr0 : p % 7 ≠ 0 := by omega
  have hs : e % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rw [Nat.odd_iff]
  have hfin : (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) ∧ e % 6 % 2 = 1 := by
    generalize p % 7 = r at *
    generalize e % 6 = s at *
    interval_cases r <;> interval_cases s <;> simp_all
  omega

end OMAStepErdos1052R31H1

open OMAStepErdos1052R31H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R31.H1 := by
  intro n hn h2 _ hprod
  have hn0 : n ≠ 0 := hn.ne'
  have hA := not_dvd_two (n.factorization 2)
  have hfact : n.factorization 7 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 7 := by
    have h1 : (2 * n).factorization 7 = n.factorization 7 := by
      rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply]
      have : (2 : ℕ).factorization 7 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
      omega
    rw [← h1, ← hprod, Nat.factorization_prod (fun p _ => by positivity),
      Finsupp.finsetSum_apply]
  have h7z : (1 + 7 ^ n.factorization 7).factorization 7 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_seven _)
  have h2z : (1 + 2 ^ n.factorization 2).factorization 7 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hA
  have hsum : n.factorization 7 = ∑ p ∈ (n.primeFactors.erase 2).erase 7,
      (1 + p ^ n.factorization p).factorization 7 := by
    rw [hfact,
      Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization 7)
        (n.primeFactors.erase 2) h7z,
      Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization 7)
        n.primeFactors h2z]
  have hc : ∀ p ∈ (n.primeFactors.erase 2).erase 7, 7 ∣ 1 + p ^ n.factorization p →
      (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) ∧ Odd (n.factorization p) := by
    intro p hp h
    simp only [Finset.mem_erase, Nat.mem_primeFactors] at hp
    apply qr7 _ _ _ h
    intro h7
    exact hp.1 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp.2.2.1).mp h7).symm
  refine ⟨hA, hsum, hc, ?_⟩
  intro h7n
  have hpos : 1 ≤ n.factorization 7 :=
    (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn0).mp h7n
  rw [hsum] at hpos
  obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ p ∈ (n.primeFactors.erase 2).erase 7, (1 + p ^ n.factorization p).factorization 7 ≠ 0)
  have hdvd : 7 ∣ 1 + q ^ n.factorization q := Nat.dvd_of_factorization_pos hqne
  exact ⟨q, hq, (hc q hq hdvd).1, (hc q hq hdvd).2, hdvd⟩
