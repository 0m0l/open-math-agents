import OMAReductions.R_OeisA236998_conjecture_1_R2

theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R2.H1 := by
  intro n p _ hp h hpos
  obtain ⟨k, hk, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  simp at hk ht
  have := hp.two_le
  have hd : p ∣ k ↔ p ∣ n - k := by
    rcases h with h | h
    · exact ⟨fun d => Nat.dvd_sub h d, fun d => by simpa [Nat.sub_sub_self (by omega : k ≤ n)] using Nat.dvd_sub h d⟩
    · exact ⟨fun d => absurd (Nat.le_of_dvd (by omega) d) (by omega), fun d => absurd (Nat.le_of_dvd (by omega) d) (by omega)⟩
  obtain ⟨c, hc, hc'⟩ : ∃ c, (p * k).totient = c * k.totient ∧ (p * (n - k)).totient = c * (n - k).totient := by
    by_cases d : p ∣ k
    · exact ⟨p, Nat.totient_mul_of_prime_of_dvd hp d, Nat.totient_mul_of_prime_of_dvd hp (hd.1 d)⟩
    · exact ⟨p - 1, Nat.totient_mul_of_prime_of_not_dvd hp d, Nat.totient_mul_of_prime_of_not_dvd hp (mt hd.2 d)⟩
  obtain ⟨r, hr⟩ := ht
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨p * k, ?_, ?_⟩
  · have := Nat.mul_lt_mul_of_pos_left (show 2 * k < n by omega) hp.pos
    simp only [Finset.mem_Icc, Nat.le_div_iff_mul_le two_pos]
    constructor <;> [nlinarith; (ring_nf at this ⊢; omega)]
  · rw [← Nat.mul_sub_left_distrib, hc, hc', if_pos ⟨c * r, by rw [mul_mul_mul_comm, hr]; ring⟩]
    decide
