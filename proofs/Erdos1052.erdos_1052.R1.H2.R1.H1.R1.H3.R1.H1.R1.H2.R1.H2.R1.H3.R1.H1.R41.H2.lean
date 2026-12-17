import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41

theorem L1 : ∀ n p q : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ∣ n → p ≠ 2 → n.factorization p = 1 → q.Prime → q ≠ 2 → q ∣ p + 1 → q ∣ n := by
  intro n p q hn hp hpn hp2 he hq hq2 hqp
  apply Erdos1052H1H2H2R1.factor_dvd_n (p := p) (d := 1)
  all_goals
    first
    | assumption
    | simpa [Nat.add_comm] using hqp
    | exact Nat.mem_primeFactors.mpr ⟨hp, hpn, Nat.ne_of_gt hn.2⟩
    | exact Nat.ne_of_gt hn.2
    | norm_num [he]

theorem L2 : ∀ p q : ℕ, p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → q ∣ p + 1 → q < p := by
  intro p q hp hp2 hq hq2 hd
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hsplit : p + 1 = 2 * (k + 1) := by omega
  have hd' : q ∣ 2 * (k + 1) := by
    simpa only [hsplit] using hd
  have hnot : ¬ q ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
    have hge := hq.two_le
    exact hq2 (by omega)
  have hkdiv : q ∣ k + 1 := (hq.dvd_mul.mp hd').resolve_left hnot
  have hqle := Nat.le_of_dvd (by omega : 0 < k + 1) hkdiv
  have hple := hp.two_le
  omega

theorem L3 : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q = 2) → ∃ c : ℕ, m = 2 ^ c := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hp
    by_cases h1 : m = 1
    · exact ⟨0, by simpa using h1⟩
    · have hmin : m.minFac = 2 :=
        hp m.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd m)
      have htwo : 2 ∣ m := by
        rw [← hmin]
        exact Nat.minFac_dvd m
      obtain ⟨k, hk⟩ := htwo
      have hmk : m = k + k := by simpa [two_mul] using hk
      have hkpos : 0 < k := by omega
      have hklt : k < m := by omega
      have hkd : k ∣ m := ⟨2, hk.trans (Nat.mul_comm 2 k)⟩
      obtain ⟨c, hc⟩ :=
        ih k hklt hkpos (fun q hq hqk => hp q hq (dvd_trans hqk hkd))
      refine ⟨c + 1, ?_⟩
      rw [hk, hc, pow_succ, Nat.mul_comm 2 (2 ^ c)]

theorem L4 : ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c := by
  intro n p hn hp hp2 hmin hfac
  obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
  apply L3 (p + 1) (Nat.succ_pos p)
  intro q hqPrime hqDvd
  by_cases hq2 : q = 2
  · exact hq2
  · have hqn : q ∣ n := L1 n p q hn hpPrime hpDvd hp2 hfac hqPrime hq2 hqDvd
    have hqMem : q ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqPrime, hqn, Nat.ne_of_gt hn.2⟩
    exact (not_lt_of_ge (hmin q hqMem hq2)
      (L2 p q hpPrime hp2 hqPrime hq2 hqDvd)).elim

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin he
  exact L4 n p hn hp hp2 hmin he
