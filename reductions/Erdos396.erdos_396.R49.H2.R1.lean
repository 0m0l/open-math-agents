import OMAReductions.R_Erdos396_erdos_396_R49

namespace OMA.R_Erdos396_erdos_396_R49_H2_R1

open Filter

open scoped Classical

/-- Kummer's local divisibility test. -/
def H1 : Prop :=
  ∀ p n a : ℕ, p.Prime → a ≤ ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % (p ^ i) + n % (p ^ i)).card → p ^ a ∣ n.centralBinom

theorem kummer : H1 := by
  intro p n a hp ha
  letI : Fact p.Prime := ⟨hp⟩
  apply (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero n)).mpr
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    padicValNat_choose' (Nat.lt_succ_self (Nat.log p (n + n)))]
  exact ha

/-- Positive upper density of simultaneous smooth values at each fixed power scale. -/
def H2 : Prop :=
  ∀ k r : ℕ, 0 < r → ∃ c : ℕ, 0 < c ∧
    ∃ᶠ N in (atTop : Filter ℕ), N ≤ c * ((Finset.Ioc k (N : ℕ)).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) → p ^ r ≤ N).card

/-- At some sufficiently small power scale the exceptional set has density zero. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ r : ℕ, 0 < r ∧ ∀ c : ℕ, 0 < c →
    ∀ᶠ N in (atTop : Filter ℕ), c * ((Finset.Ioc k (N : ℕ)).filter fun n =>
    ∃ p a : ℕ, p.Prime ∧ p ^ r ≤ N ∧ p ^ a ∣ n.descFactorial (k + 1) ∧ ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % (p ^ i) + n % (p ^ i)).card < a).card < N

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R49.H2 := by
  classical
  intro localTest hs hb k
  obtain ⟨r, hr, hzero⟩ := hb k
  obtain ⟨c, hc, hpos⟩ := hs k r hr
  obtain ⟨N, hN, hsmall⟩ := (hpos.and_eventually (hzero c hc)).exists
  obtain ⟨n, hn, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_mul_lt_mul_left (hsmall.trans_le hN))
  obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hn
  have hd : n.descFactorial (k + 1) ∣ n.centralBinom := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hpow
    apply localTest p n a hp
    by_contra! h
    have hpd := dvd_trans (dvd_pow_self p (show a ≠ 0 by omega)) hpow
    apply hout
    exact Finset.mem_filter.mpr ⟨hi, p, a, hp, hf p hp hpd, hpow, h⟩
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
  obtain ⟨t, ht⟩ := hd
  refine ⟨n, (Finset.mem_Ioc.mp hi).1, ?_, ?_⟩
  · exact ⟨_, ht.trans (mul_assoc _ _ _)⟩
  · rw [ht, mul_assoc, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
    exact dvd_mul_right _ _

end OMA.R_Erdos396_erdos_396_R49_H2_R1
