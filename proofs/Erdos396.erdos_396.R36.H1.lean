import OMAReductions.R_Erdos396_erdos_396_R36
import Mathlib

/-! Kummer: for `2 * n < p ^ 3` the valuation of `centralBinom n = choose (n + n) n` at `p` counts the
carries of `n + n` in base `p` at digits 1 and 2 (`Nat.factorization_choose'` with bound 3). If moreover
`2 * k < p` and `p` divides `n (n - 1) ... (n - k)`, then `n % p ≤ k`, so the first carry vanishes and the
valuation is at most 1; the divisibility equivalence follows from `Nat.factorization_le_iff_dvd`. -/

namespace E396R36H1

theorem cb (n p : ℕ) (hp : p.Prime) (h : 2 * n < p ^ 3) :
    (n.centralBinom).factorization p =
      (if p ≤ 2 * (n % p) then 1 else 0) + (if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) := by
  have hlog : Nat.log p (n + n) < 3 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · rw [← two_mul]; exact Nat.log_lt_of_lt_pow (by omega) h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have hI : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hI, Finset.filter_insert, Finset.filter_singleton, pow_one, ← two_mul, ← two_mul]
  split_ifs <;> simp_all

theorem modle {k n p : ℕ} (hkn : k < n) (hp : p.Prime) (hkp : k < p)
    (hd : p ∣ n.descFactorial (k + 1)) : n % p ≤ k := by
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨i, hi, hdi⟩ := (hp.prime.dvd_finset_prod_iff _).mp hd
  rw [Finset.mem_range] at hi
  obtain ⟨c, hc⟩ := hdi
  have hn : n = i + p * c := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem dfne {k n : ℕ} (hkn : k < n) : n.descFactorial (k + 1) ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

theorem part2 (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (hkp : 2 * k < p) (hnp : 2 * n < p ^ 3) :
    (p ∣ n.descFactorial (k + 1) →
      (n.centralBinom).factorization p = if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
      (p ∣ n.descFactorial (k + 1) →
        ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧ p ^ 2 ≤ 2 * (n % p ^ 2))) := by
  have h1 : p ∣ n.descFactorial (k + 1) →
      (n.centralBinom).factorization p = if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0 := by
    intro hd
    have hm := modle hkn hp (by omega) hd
    rw [cb n p hp hnp, if_neg (by omega), zero_add]
  refine ⟨h1, ?_⟩
  have hne := dfne hkn
  have e1 : p ∣ n.descFactorial (k + 1) ↔ 1 ≤ (n.descFactorial (k + 1)).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hne, pow_one]
  have e2 : p ^ 2 ∣ n.descFactorial (k + 1) ↔ 2 ≤ (n.descFactorial (k + 1)).factorization p :=
    hp.pow_dvd_iff_le_factorization hne
  by_cases hd : p ∣ n.descFactorial (k + 1)
  · rw [h1 hd, e2]
    have := e1.mp hd
    by_cases hc : p ^ 2 ≤ 2 * (n % p ^ 2)
    · rw [if_pos hc]; constructor
      · intro hv _; exact ⟨by omega, hc⟩
      · intro h; have := (h hd).1; omega
    · rw [if_neg hc]; constructor
      · intro hv; omega
      · intro h; exact absurd (h hd).2 hc
  · have h0 : (n.descFactorial (k + 1)).factorization p = 0 := by
      by_contra hc; exact hd (e1.mpr (by omega))
    rw [h0]; exact ⟨fun _ h => absurd h hd, fun _ => Nat.zero_le _⟩

end E396R36H1

open E396R36H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R36.H1 := by
  refine ⟨cb, part2, ?_⟩
  intro k n hkn
  rw [← Nat.factorization_le_iff_dvd (dfne hkn) (Nat.centralBinom_ne_zero n), Finsupp.le_def]
  constructor
  · intro h
    exact ⟨fun p _ _ => h p, fun p hp hkp hnp => (part2 k n p hkn hp hkp hnp).2.mp (h p)⟩
  · rintro ⟨h1, h2⟩ p
    by_cases hp : p.Prime
    · by_cases hc : p ≤ 2 * k ∨ p ^ 3 ≤ 2 * n
      · exact h1 p hp hc
      · push_neg at hc
        exact (part2 k n p hkn hp hc.1 hc.2).2.mpr (h2 p hp hc.1 hc.2)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
