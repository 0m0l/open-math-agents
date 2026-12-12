import OMAReductions.R_Erdos396_erdos_396_R20

namespace OMA.R_Erdos396_erdos_396_R20_H2_R1

open Finset

/-- A terminal string of maximal base-p digits forces a carry at every position. -/
def H1 : Prop :=
  ∀ n p a : ℕ, p.Prime → p ^ a ∣ n + 1 → a ≤ n.centralBinom.factorization p

/-- Sieve problem on a progression. Outside the small primes, require squarefree
shifts and just one upper-half residue at a power of each prime divisor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ (2 * k + 1) ∣ n + 1 ∧
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → k + 1 < p → p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 0 < j ∧ p ^ j ≤ 2 * (n % p ^ j)

lemma carries (n p b : ℕ) (hp : p.Prime) (hb : Nat.log p (n + n) < b) :
    n.centralBinom.factorization p =
      #{j ∈ Ico 1 b | p ^ j ≤ n % p ^ j + n % p ^ j} := by
  simpa only [Nat.centralBinom, two_mul] using Nat.factorization_choose' (k := n) (n := n) hp hb

lemma terminal_digits : H1 := by
  intro n p a hp hd
  rw [carries n p (Nat.log p (n+n) + a + 1) hp (by omega)]
  suffices Ico 1 (a+1) ⊆ {j ∈ Ico 1 (Nat.log p (n+n) + a + 1) |
      p ^ j ≤ n % p ^ j + n % p ^ j} by
    simpa using card_le_card this
  intro j hj
  obtain ⟨hl, hu⟩ := mem_Ico.mp hj
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, by omega⟩, ?_⟩
  have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega : j ≤ a)).trans hd
  have hpow : 2 ≤ p ^ j := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hm := Nat.mod_eq_zero_of_dvd hdj
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p ^ j)] at hm
  by_contra! h
  rw [Nat.mod_eq_of_lt (by omega : n % p ^ j + 1 < p ^ j)] at hm
  exact Nat.succ_ne_zero _ hm

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R20.H2 := by
  intro hsmall hsieve _ k
  obtain ⟨n, hn, hd, hs⟩ := hsieve k
  refine ⟨n, hn, fun i hi => ?_⟩
  have hni : n - i ≠ 0 := by omega
  have hf := k.factorial_pos.ne'
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hni hf) (Nat.centralBinom_ne_zero n)).mp
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul hni hf, Finsupp.add_apply]
  by_cases hpk : p ≤ k + 1
  · have hdiv : p ^ (2*k+1) ∣ n+1 :=
      (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) _).trans hd
    have hshift : (n-i).factorization p < k+1 := by
      by_contra! h
      have hsub := (hp.pow_dvd_iff_le_factorization hni).mpr h
      have hadd : p ^ (k+1) ∣ n+1 := (pow_dvd_pow p (by omega : k+1 ≤ 2*k+1)).trans hdiv
      have hdiff := Nat.dvd_sub hadd hsub
      rw [show n+1-(n-i) = i+1 by omega] at hdiff
      have hbound := Nat.le_of_dvd (by omega : 0 < i+1) hdiff
      have hlt := (show k+1 < 2 ^ (k+1) from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le (k+1))
      omega
    have hfac := (Nat.factorization_factorial_le_div_pred hp k).trans (Nat.div_le_self _ _)
    exact le_trans (by omega) (hsmall n p (2*k+1) hp hdiv)
  · rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ k.factorial from
      fun h => hpk (Nat.le_succ_of_le (hp.dvd_factorial.mp h))), add_zero]
    by_cases hpd : p ∣ n-i
    swap
    · simp [Nat.factorization_eq_zero_of_not_dvd hpd]
    obtain ⟨hsq, j, hj, hc⟩ := hs i hi p hp (by omega) hpd
    have hlt := lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization hni).mpr hsq)
    refine le_trans (by omega : (n-i).factorization p ≤ 1) ?_
    rw [carries n p (Nat.log p (n+n) + j + 1) hp (by omega)]
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, by rwa [two_mul] at hc⟩⟩

end OMA.R_Erdos396_erdos_396_R20_H2_R1
