import OMAReductions.R_Erdos396_erdos_396_R21

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R21.H1 := by
  have htele : ∀ m n : ℕ,
      ((n + m).descFactorial m) * (n + m).centralBinom =
        2 ^ m * (∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * n.centralBinom := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      have hstep : (n + m + 1) * (n + m + 1).centralBinom =
          2 * (2 * (n + m) + 1) * (n + m).centralBinom := by
        have h := Nat.succ_mul_centralBinom_succ (n + m)
        linarith
      have hdesc : (n + (m + 1)).descFactorial (m + 1) =
          (n + m + 1) * (n + m).descFactorial m := by
        rw [show n + (m + 1) = (n + m) + 1 by omega]
        exact Nat.succ_descFactorial_succ (n + m) m
      rw [hdesc, show n + (m + 1) = n + m + 1 by omega, Finset.prod_range_succ, pow_succ]
      calc (n + m + 1) * (n + m).descFactorial m * (n + m + 1).centralBinom
          = (n + m).descFactorial m * ((n + m + 1) * (n + m + 1).centralBinom) := by ring
        _ = (n + m).descFactorial m * (2 * (2 * (n + m) + 1) * (n + m).centralBinom) := by rw [hstep]
        _ = 2 * (2 * (n + m) + 1) * ((n + m).descFactorial m * (n + m).centralBinom) := by ring
        _ = 2 * (2 * (n + m) + 1) * (2 ^ m * (∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * n.centralBinom) := by rw [ih n]
        _ = 2 ^ m * 2 * ((∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * (2 * (n + m) + 1)) * n.centralBinom := by ring
  have hcop1 : ∀ k n p : ℕ, k < n → p.Prime → 2 * k + 1 < p → p ∣ n.descFactorial (k + 1) →
      Nat.Coprime p ((n + (k + 1)).descFactorial (k + 1)) := by
    intro k n p hkn hp hpk hpdvd
    rw [Nat.descFactorial_eq_prod_range] at hpdvd
    obtain ⟨i, hi, hpi⟩ := ((Nat.Prime.prime hp).dvd_finset_prod_iff _).mp hpdvd
    have hi_lt : i < k + 1 := Finset.mem_range.mp hi
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdiv2
    rw [Nat.descFactorial_eq_prod_range] at hdiv2
    obtain ⟨j, hj, hpj⟩ := ((Nat.Prime.prime hp).dvd_finset_prod_iff _).mp hdiv2
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj
    have hdiff : (n + (k + 1) - j) - (n - i) = k + 1 + i - j := by omega
    have hpd : p ∣ k + 1 + i - j := by
      rw [← hdiff]
      exact Nat.dvd_sub hpj hpi
    have hle : p ≤ k + 1 + i - j := Nat.le_of_dvd (by omega) hpd
    omega
  have hcop2 : ∀ k n p : ℕ, k < n → p.Prime → 4 * k + 2 < p → p ∣ n.descFactorial (k + 1) →
      Nat.Coprime p (2 ^ (k + 1) * ∏ j ∈ Finset.range (k + 1), (2 * (n + j) + 1)) := by
    intro k n p hkn hp hpk hpdvd
    rw [Nat.descFactorial_eq_prod_range] at hpdvd
    obtain ⟨i, hi, hpi⟩ := ((Nat.Prime.prime hp).dvd_finset_prod_iff _).mp hpdvd
    have hi_lt : i < k + 1 := Finset.mem_range.mp hi
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdiv2
    rcases hp.dvd_mul.mp hdiv2 with hp2 | hprod
    · have hp_dvd_2 : p ∣ 2 := hp.dvd_of_dvd_pow hp2
      have hle := Nat.le_of_dvd (by decide) hp_dvd_2
      omega
    · obtain ⟨j, hj, hpj⟩ := ((Nat.Prime.prime hp).dvd_finset_prod_iff _).mp hprod
      have hj_lt : j < k + 1 := Finset.mem_range.mp hj
      have h2pi : p ∣ 2 * (n - i) := dvd_mul_of_dvd_right hpi 2
      have hdiff : (2 * (n + j) + 1) - 2 * (n - i) = 2 * j + 2 * i + 1 := by omega
      have hpd : p ∣ 2 * j + 2 * i + 1 := by
        rw [← hdiff]
        exact Nat.dvd_sub hpj h2pi
      have hle : p ≤ 2 * j + 2 * i + 1 := Nat.le_of_dvd (by omega) hpd
      omega
  exact ⟨htele, hcop1, hcop2⟩
