import OMAReductions.R_Erdos396_erdos_396_R51_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R51_H2_R3.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R51_H2_R3.H1
  have key : ∀ r n u v w : ℕ, r.Prime → n = r * r * u + (r * v + w) → v < r → w < r →
      r ≤ 2 * v → r ∣ n.centralBinom := by
    intro r n u v w hr hn hv hw h2
    have hr1 := hr.one_lt
    have hlt : r * v + w < r * r := by nlinarith
    have hmod : n % r ^ 2 = r * v + w := by
      rw [hn, sq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hle : r ^ 2 ≤ n + n := by
      rw [hn, sq]; nlinarith
    have hlog : 2 ≤ Nat.log r (n + n) := Nat.le_log_of_pow_le hr1 hle
    apply Nat.dvd_of_factorization_pos
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hr (Nat.lt_succ_self (Nat.log r (n + n)))]
    apply Nat.pos_iff_ne_zero.mp
    apply Finset.card_pos.mpr
    refine ⟨2, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ico, hmod]
    refine ⟨⟨by norm_num, by omega⟩, ?_⟩
    rw [sq]; nlinarith
  intro k p q
  dsimp only
  intro hp hq hap hpq hlow hmid hhigh
  set a := k + 1 with ha
  obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
  have hd : a * d < p := by nlinarith
  have hpd : p ≤ 2 * a * d := by nlinarith
  have hkd : 2 * (p - k * d) ≥ p + d := by
    have : (2 * a - 1) = 2 * k + 1 := by omega
    rw [this] at hhigh
    have h1 : k * d < p := by nlinarith
    have : (2 * k + 1) * (p + d) ≤ 2 * a * p := hhigh
    zify [h1.le] at this ⊢
    push_cast [ha] at this
    nlinarith
  have hpdvd : p ∣ (a * p * (p + d) + k).centralBinom := by
    apply key p _ a (a * d) k hp _ hd (by omega) (by linarith)
    ring
  have hqdvd : (p + d) ∣ (a * p * (p + d) + k).centralBinom := by
    have h1 : k * d < p := by nlinarith
    apply key (p + d) _ k (p - k * d) k hq _ (by omega) (by omega) (by omega)
    zify [h1.le]; push_cast [ha]; ring
  have hadvd : a ∣ (a * p * (p + d) + k).centralBinom := by
    refine dvd_trans ?_ (Nat.succ_dvd_centralBinom _)
    exact ⟨p * (p + d) + 1, by rw [ha]; ring⟩
  have hcap : Nat.Coprime a p := (Nat.coprime_of_lt_prime (by omega) hap hp).symm
  have hcaq : Nat.Coprime a (p + d) := (Nat.coprime_of_lt_prime (by omega) (by omega) hq).symm
  have hcpq : Nat.Coprime p (p + d) := (Nat.coprime_primes hp hq).mpr (by omega)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left hcaq hcpq)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcap hadvd hpdvd) hqdvd
