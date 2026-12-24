import OMAReductions.R_Erdos396_erdos_396_R18

namespace OMA.R_Erdos396_erdos_396_R18_H2_R1

open Finset OMA.R_Erdos396_erdos_396_R18

/-- A terminal block of maximal digits pays for the factorial of its length. -/
def H1 : Prop :=
  ∀ p n m : ℕ, p.Prime → p ^ m ∣ n + 1 →
    m.factorial.factorization p ≤ n.centralBinom.factorization p

/-- Avoid sparse carries above each prime power hitting the short interval.
For p > 2k+2 the lower e scales cannot carry since n mod p^e = i ≤ k. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * (k + 1) → p ^ (k + 1) ∣ n + 1) ∧
    ∀ p i e : ℕ, p.Prime → 2 * (k + 1) < p → i ≤ k → 0 < e →
      p ^ e ∣ n - i →
      e ≤ #{j ∈ Ico (e + 1) (Nat.log p (n + n) + 1) |
        p ^ j ≤ n % p ^ j + n % p ^ j}

lemma carries (p n : ℕ) (hp : p.Prime) :
    n.centralBinom.factorization p =
      #{j ∈ Ico 1 (Nat.log p (n + n) + 1) | p ^ j ≤ n % p ^ j + n % p ^ j} := by
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _)]

lemma small : H1 := by
  intro p n m hp hd
  have hm : m ≤ Nat.log p (n + n) := by
    by_cases hn : n = 0
    · subst n
      by_cases hz : m = 0
      · simp [hz]
      have h := Nat.le_of_dvd (by decide : 0 < 0 + 1) hd
      have h' := Nat.pow_le_pow_right hp.pos (show 1 ≤ m by omega)
      simp only [pow_one] at h'
      have := hp.two_le
      omega
    exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (by omega) hd).trans (by omega))
  rw [carries p n hp]
  refine (Nat.factorization_factorial_le_div_pred hp m).trans
    ((Nat.div_le_self _ _).trans ?_)
  have hc : (Ico 1 (m + 1)).card = m := by simp
  refine le_trans (le_of_eq hc.symm) ?_
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj, hj'⟩ := mem_Ico.mp hj
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, ?_⟩
  have hpow : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
  have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hd
  rw [add_comm] at hdj
  have h := Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hdj
    (fun d => (Nat.not_le_of_lt hpow) (Nat.le_of_dvd Nat.one_pos d))
  rw [Nat.mod_eq_of_lt hpow] at h
  omega

lemma product_eq (n : ℕ) :
    n.factorial * n.centralBinom = 2 ^ n * ∏ j ∈ range n, (2 * j + 1) := by
  induction n with
  | zero => simp [Nat.centralBinom]
  | succ n ih =>
    rw [Nat.factorial_succ, mul_comm (n + 1), mul_assoc, Nat.succ_mul_centralBinom_succ,
      prod_range_succ, pow_succ]
    rw [show n.factorial * (2 * (2 * n + 1) * n.centralBinom) =
      n.factorial * n.centralBinom * (2 * (2 * n + 1)) by ring, ih]
    ring

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R18.H2 := by
  intro hs hw k hb
  obtain ⟨n, hn, hlow, hhigh⟩ := hw k
  refine ⟨n, hn, hb n hn (hlow 2 Nat.prime_two (by omega)), ?_⟩
  intro p hp hp2 hd
  rw [← odd_prime_sum_eq product_eq n hp2, add_comm _ (n.factorial.factorization p)]
  apply Nat.add_le_add_left
  rw [descFactorial_factorization_eq_sum (by omega)]
  by_cases hl : p ≤ 2 * (k + 1)
  · have h := hlow p hp hl
    refine le_trans (le_of_eq ?_) (hs p n (k + 1) hp h)
    rw [factorial_factorization_eq_sum]
    exact sum_congr rfl fun i hi => valuation_sub_eq_of_pow_dvd hp
      (Nat.le_of_lt_succ (mem_range.mp hi)) hn h
  push Not at hl
  obtain ⟨i, hi, hdi⟩ : ∃ i ∈ range (k + 1), p ∣ n - i := by
    by_contra! h
    have hpos := hp.factorization_pos_of_dvd (descFactorial_ne_zero_of_le hn) hd
    rw [descFactorial_factorization_eq_sum hn, sum_eq_zero
      (fun j hj => Nat.factorization_eq_zero_of_not_dvd (h j hj))] at hpos
    omega
  have hik := mem_range.mp hi
  rw [sum_eq_single_of_mem i hi]
  · have he := hp.factorization_pos_of_dvd (show n - i ≠ 0 by omega) hdi
    rw [carries p n hp]
    refine (hhigh p i _ hp hl (by omega) he
      ((hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl)).trans ?_
    apply card_le_card
    intro j hj
    simp only [mem_filter, mem_Ico] at *
    exact ⟨⟨by omega, hj.1.2⟩, hj.2⟩
  · intro j hj hji
    have hjk := mem_range.mp hj
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdj
    rcases lt_or_gt_of_ne hji with h | h
    · have := Nat.le_of_dvd (show 0 < (n - j) - (n - i) by omega) (Nat.dvd_sub hdj hdi)
      omega
    · have := Nat.le_of_dvd (show 0 < (n - i) - (n - j) by omega) (Nat.dvd_sub hdi hdj)
      omega

end OMA.R_Erdos396_erdos_396_R18_H2_R1
