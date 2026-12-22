import OMAReductions.R_Erdos396_erdos_396_R41

namespace OMA.R_Erdos396_erdos_396_R41_H2_R1

/-- Finite CRT problem. For each small prime choose L with p^L > k+1,
then prescribe k+1 - p^L modulo p^(L+1+v_p((k+1)!)).
All positions from L+1 through the modulus exponent carry. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ a d : ℕ, 0 < d ∧
    (∀ p : ℕ, p.Prime → p ∣ d → p ≤ k + 1) ∧
    ∀ t p : ℕ, p.Prime → p ≤ k + 1 →
      ∃ L : ℕ, k + 1 < p ^ L ∧ (a + d * t) % p ^ L = k + 1 ∧
        Finset.Ico (L + 1) (L + 1 + (k + 1).factorial.factorization p) ⊆
          ((Finset.Ico 1 (Nat.log p ((a + d * t) + (a + d * t)) + 1)).filter
    (fun i => p ^ i ≤ (a + d * t) % p ^ i + (a + d * t) % p ^ i))

/-- Sieve problem in a progression supported on small primes. Each individual
shift must avoid large prime squares and large prime factors with no carry. -/
def H2 : Prop :=
  ∀ k a d : ℕ, 0 < d → (∀ p : ℕ, p.Prime → p ∣ d → p ≤ k + 1) →
    ∃ t : ℕ, k < a + d * t ∧
      ∀ j : ℕ, j ≤ k → ∀ p : ℕ, p.Prime → k + 1 < p → p ∣ a + d * t - j →
        ¬ p ^ 2 ∣ a + d * t - j ∧ (((Finset.Ico 1 (Nat.log p ((a + d * t) + (a + d * t)) + 1)).filter
    (fun i => p ^ i ≤ (a + d * t) % p ^ i + (a + d * t) % p ^ i))).Nonempty

lemma count_carries (n p : ℕ) (hp : p.Prime) :
    ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
    (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card = n.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self _)]

lemma single_shift (n m p : ℕ) (hm : m ≤ n) (hmp : m < p) (hp : p.Prime)
    (hd : p ∣ n.descFactorial m) :
    ∃ j : ℕ, j < m ∧ p ∣ n - j ∧
      (n.descFactorial m).factorization p = (n - j).factorization p := by
  induction m with
  | zero => simp [hp.ne_one] at hd
  | succ m ih =>
    rw [Nat.descFactorial_succ] at hd ⊢
    rw [Nat.factorization_mul (by omega) (Nat.descFactorial_pos.mpr (by omega)).ne',
      Finsupp.add_apply]
    by_cases h : p ∣ n.descFactorial m
    · obtain ⟨j, hj, hjp, he⟩ := ih (by omega) (by omega) h
      have hn : ¬ p ∣ n - m := by
        intro hf
        have hsub := Nat.dvd_sub hjp hf
        have := Nat.le_of_dvd (show 0 < n - j - (n - m) by omega) hsub
        omega
      exact ⟨j, by omega, hjp, by rw [Nat.factorization_eq_zero_of_not_dvd hn, zero_add, he]⟩
    · exact ⟨m, by omega, (hp.dvd_mul.mp hd).resolve_right h,
        by rw [Nat.factorization_eq_zero_of_not_dvd h, add_zero]⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R41.H2 := by
  intro small large k
  obtain ⟨a, d, hd, hs, hall⟩ := small k
  obtain ⟨t, ht, good⟩ := large k a d hd hs
  refine ⟨a + d * t, ht, ?_⟩
  intro p hp hdv
  rw [← count_carries _ _ hp]
  by_cases h : p ≤ k + 1
  · obtain ⟨L, hl, hr, hc⟩ := hall t p hp h
    refine Or.inl ⟨L, hl, hr, ?_⟩
    simpa using Finset.card_le_card hc
  · right
    obtain ⟨j, hj, hjp, he⟩ := single_shift _ _ p ht (by omega) hp hdv
    obtain ⟨hsq, hc⟩ := good j (by omega) p hp (by omega) hjp
    rw [he]
    have hb : (a + d * t - j).factorization p < 2 := by
      by_contra! hle
      exact hsq ((pow_dvd_pow p hle).trans (Nat.ordProj_dvd _ _))
    have := Finset.card_pos.mpr hc
    omega

end OMA.R_Erdos396_erdos_396_R41_H2_R1
