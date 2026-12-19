import OMAReductions.R_Erdos396_erdos_396_R9_H2_R3

theorem OMA.aux_sum_val_factorial (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)]
    ring

theorem OMA.aux_sum_shift (p k n E : ℕ) [hp : Fact p.Prime] (hkn : k < n) (hd : p ^ E ∣ n + 1)
    (hE : padicValNat p (k + 1).factorial < E) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (k + 1).factorial := by
  rw [← OMA.aux_sum_val_factorial]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < k + 1 := Finset.mem_range.mp hi
  have hne : n - i ≠ 0 := by omega
  have hsum : n - i + (i + 1) = n + 1 := by omega
  have hiff : ∀ j, j ≤ E → (p ^ j ∣ n - i ↔ p ^ j ∣ i + 1) := by
    intro j hj
    have hj' : p ^ j ∣ n - i + (i + 1) := by
      rw [hsum]; exact (pow_dvd_pow p hj).trans hd
    exact ⟨fun h => (Nat.dvd_add_right h).mp hj', fun h => (Nat.dvd_add_left h).mp hj'⟩
  have hb1 : padicValNat p (i + 1) < E := by
    have h1 : i + 1 ∣ (k + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    have h2 : p ^ padicValNat p (i + 1) ∣ (k + 1).factorial := pow_padicValNat_dvd.trans h1
    have := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp h2
    omega
  have hb2 : padicValNat p (n - i) < E := by
    by_contra hcon
    have h1 : p ^ E ∣ n - i := (pow_dvd_pow p (not_lt.mp hcon)).trans pow_padicValNat_dvd
    have h2 : p ^ E ∣ i + 1 := (hiff _ le_rfl).mp h1
    have := (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).mp h2
    omega
  apply le_antisymm
  · exact (padicValNat_dvd_iff_le (by omega)).mp ((hiff _ hb2.le).mp pow_padicValNat_dvd)
  · exact (padicValNat_dvd_iff_le hne).mp ((hiff _ hb1.le).mpr pow_padicValNat_dvd)

theorem OMA.aux_carries (p n E : ℕ) [hp : Fact p.Prime] (hn : 0 < n) (hd : p ^ E ∣ n + 1) :
    E ≤ padicValNat p (Nat.centralBinom n) := by
  have hp2 := hp.out.two_le
  rw [Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_succ_self _)]
  have hsub : Finset.Ico 1 (E + 1) ⊆ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + (2 * n - n) % p ^ i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hdi : p ^ i ∣ n + 1 := (pow_dvd_pow p (by omega : i ≤ E)).trans hd
    have hpi : 2 ≤ p ^ i := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ i := Nat.pow_le_pow_right (by omega) hi.1
    have hle : p ^ i ≤ n + 1 := Nat.le_of_dvd (by omega) hdi
    have hmod : n % p ^ i = p ^ i - 1 := by
      obtain ⟨c, hc⟩ := hdi
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0] at hc; omega
        · exact h0
      have e : n = (p ^ i - 1) + p ^ i * (c - 1) := by
        have : p ^ i * c = p ^ i * (c - 1) + p ^ i := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hi.1, ?_⟩, ?_⟩
    · by_contra hcon
      have h1 : Nat.log p (2 * n) < i := by omega
      have := Nat.lt_pow_of_log_lt hp.out.one_lt h1
      omega
    · have e2 : 2 * n - n = n := by omega
      rw [e2, hmod]; omega
  have := Finset.card_le_card hsub
  simpa using this

theorem OMA.aux_digit_sum_two (n : ℕ) : (Nat.digits 2 n).sum = padicValNat 2 (Nat.centralBinom n) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (k := n) (n := 2 * n) (by omega)
  have e2 : 2 * n - n = n := by omega
  have hd : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
    rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * n)]
    simp
  rw [e2, hd, ← Nat.centralBinom_eq_two_mul_choose] at h
  simp at h
  omega

theorem OMA.aux_main : ∀ k B : ℕ, 2 ≤ B → k < B →
    let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
    k + 1 < M ∧
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
      ∀ t : ℕ, let n := M * (t + 1) - 1
        ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) ≤ (Nat.digits 2 n).sum ∧
        ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B →
          (n.descFactorial (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p := by
  intro k B hB hk M
  set P := ∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q with hP
  have hmemP : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ P := by
    intro p hp hpB
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  have hPpos : 0 < P := Finset.prod_pos (fun q hq => (Finset.mem_filter.mp hq).2.pos)
  have hP2 : 2 ≤ P := Nat.le_of_dvd hPpos (hmemP 2 Nat.prime_two hB)
  have hfk : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial _
  have hM : k + 1 < M := by
    have : (k + 1).factorial * 2 ≤ (k + 1).factorial * P := Nat.mul_le_mul_left _ hP2
    show k + 1 < (k + 1).factorial * P
    omega
  refine ⟨hM, ?_, ?_⟩
  · intro p hp hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · have := (Nat.Prime.dvd_factorial hp).mp h
      omega
    · skip
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp h
      rw [Finset.mem_filter, Finset.mem_range] at hq
      have := (Nat.prime_dvd_prime_iff_eq hp hq.2).mp hpq
      omega
  · intro t n
    have hMn : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hn1 : n + 1 = M * (t + 1) := by show M * (t + 1) - 1 + 1 = M * (t + 1); omega
    have hkn : k < n := by show k < M * (t + 1) - 1; omega
    have hdvd : ∀ p : ℕ, p.Prime → p ≤ B → p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 := by
      intro p hp hpB
      rw [hn1, pow_succ]
      exact Dvd.dvd.mul_right (Nat.mul_dvd_mul pow_padicValNat_dvd (hmemP p hp hpB)) _
    have hall : ∀ p : ℕ, p.Prime → p ≤ B →
        ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ padicValNat p (Nat.centralBinom n) := by
      intro p hp hpB
      have : Fact p.Prime := ⟨hp⟩
      rw [OMA.aux_sum_shift p k n _ hkn (hdvd p hp hpB) (Nat.lt_succ_self _)]
      exact le_trans (Nat.le_succ _) (OMA.aux_carries p n _ (by omega) (hdvd p hp hpB))
    refine ⟨?_, ?_⟩
    · rw [OMA.aux_digit_sum_two]
      exact hall 2 Nat.prime_two hB
    · intro p hp _ hpB
      have : Fact p.Prime := ⟨hp⟩
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
        have := Finset.mem_range.mp hi; omega)]
      rw [Finsupp.finsetSum_apply]
      simp only [Nat.factorization_def _ hp]
      exact hall p hp hpB

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R3.H3 := OMA.aux_main
