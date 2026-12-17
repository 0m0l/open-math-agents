import FormalConjectures.ErdosProblems.«727»

private lemma carry (n M d : ℕ) (h1 : 2 * (M * d) + M ≤ 2 * n) (h2 : n < M * (d + 1)) :
    M ≤ 2 * (n % M) := by
  have hd : n / M = d := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  have := Nat.div_add_mod n M; rw [hd] at this; omega

private lemma val_ge (r n : ℕ) (hr : r.Prime) (S : Finset ℕ)
    (hS : ∀ i ∈ S, 1 ≤ i ∧ r ^ i ≤ 2 * (n % r ^ i)) : r ^ S.card ∣ (n + n).choose n := by
  have : Fact r.Prime := ⟨hr⟩
  rw [padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne', padicValNat_choose' (lt_add_one _)]
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨h1, h2⟩ := hS i hi
  have := Nat.le_log_of_pow_le hr.one_lt (by have := Nat.mod_le n (r ^ i); omega : r ^ i ≤ n + n)
  rw [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, by omega⟩, by omega⟩

private lemma two_carry (r n : ℕ) (hr : r.Prime) (hd : r ∣ n + 1) (h2 : r ^ 2 ≤ 2 * (n % r ^ 2)) :
    r ^ 2 ∣ (n + n).choose n := by
  have hr2 := hr.two_le
  have h1 : r ≤ 2 * (n % r) := by
    have := (Nat.mod_eq_sub_iff (by decide : 0 < 1) (by omega : 1 ≤ r)).2 hd; omega
  simpa [Finset.card_pair (by decide : (1 : ℕ) ≠ 2)] using val_ge r n hr {1, 2} (by simp [h1, h2])

theorem OMA.solution : type_of% @Erdos727.erdos_727.variants.k_1 := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  have hN : N + 2 < 4 ^ (N + 2) := Nat.lt_pow_self (by norm_num)
  have h16 : 16 ≤ 4 ^ (N + 2) :=
    (show 16 = 4 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨p, hp, hXp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (4 ^ (N + 2)) (by omega)
  have hpair : ∃ a b, a.Prime ∧ b.Prime ∧ p ≤ a ∧ 8 * a ≤ 11 * p ∧
      ((3 * a < 2 * b ∧ b < 2 * a) ∨ (11 * a < 8 * b ∧ 2 * b < 3 * a)) := by
    have hle : p ≤ 11 * p / 8 := by omega
    let q := Nat.findGreatest Nat.Prime (11 * p / 8)
    have hq : q.Prime := Nat.findGreatest_spec hle hp
    have hpq : p ≤ q := Nat.le_findGreatest hle hp
    have hqle : q ≤ 11 * p / 8 := Nat.findGreatest_le _
    obtain ⟨q', hq', hlt, hle2⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
    have hbig : 11 * p / 8 < q' := by_contra fun hc => Nat.findGreatest_is_greatest hlt (not_lt.1 hc) hq'
    obtain ⟨u, hu⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨v, hv⟩ := hq.odd_of_ne_two (by omega)
    obtain ⟨w, hw⟩ := hq'.odd_of_ne_two (by omega)
    by_cases hc : q' < 2 * p
    · exact ⟨p, q', hp, hq', le_rfl, by omega, by omega⟩
    · exact ⟨q, q', hq, hq', hpq, by omega, by omega⟩
  obtain ⟨a, b, ha, hb, hpa, hap, hcase⟩ := hpair
  have ha2 := ha.two_le; have hb2 := hb.two_le; have hab := Nat.mul_le_mul_left a hb2
  suffices ∃ n, N < n ∧ (n + 1) ^ 2 ∣ (n + n).choose n by
    obtain ⟨n, hn, c, hc⟩ := this
    refine ⟨n, ⟨c, ?_⟩, hn⟩
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + n by omega)
    rw [Nat.add_sub_cancel] at h1
    rw [two_mul, ← h1, hc, Nat.factorial_succ]; ring
  rcases hcase with ⟨c1a, c1b⟩ | ⟨c4a, c4b⟩
  · let n := a * b - 1
    have hn : n + 1 = a * b := by omega
    have hP := two_carry a n ha ⟨b, hn⟩ (by
      have := Nat.mul_le_mul_left a (show 3 * a + 1 ≤ 2 * b by omega)
      have := Nat.mul_le_mul_left a (show b ≤ 2 * a by omega)
      exact carry n (a ^ 2) 1 (by nlinarith) (by nlinarith))
    have hQ := two_carry b n hb ⟨a, by simpa [Nat.mul_comm] using hn⟩ (by
      have := Nat.mul_le_mul_left b (show b + 1 ≤ 2 * a by omega)
      have := Nat.mul_le_mul_left b (show a + 1 ≤ b by omega)
      exact carry n (b ^ 2) 0 (by nlinarith) (by nlinarith))
    refine ⟨n, by omega, ?_⟩
    rw [show (n + 1) ^ 2 = a ^ 2 * b ^ 2 by rw [hn]; ring]
    exact (Nat.Coprime.pow 2 2 ((Nat.coprime_primes ha hb).2 (by omega))).mul_dvd_of_dvd_of_dvd hP hQ
  · let n := 4 * (a * b) - 1
    have hn : n + 1 = 4 * (a * b) := by omega
    have hno : ∀ k, a * b - 1 ≠ 2 ^ k := fun k hk => by
      have h : a * b = 2 ^ k + 1 := by omega
      have m3 (i : ℕ) : 16 ^ i % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      have m5 (i : ℕ) : 16 ^ i % 5 = 1 := by rw [Nat.pow_mod]; norm_num
      have e16 (i : ℕ) : 2 ^ (4 * i) = 16 ^ i := by rw [pow_mul]; norm_num
      have sp (r : ℕ) (hr : r.Prime) (hr1 : r < a) (hr2 : r < b) (hd : r ∣ a * b) : False := by
        rcases hr.dvd_mul.1 hd with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hr ha).1 h; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr hb).1 h; omega
      obtain ⟨i, rfl | rfl | rfl | rfl⟩ :
          ∃ i, k = 4 * i ∨ k = 4 * i + 1 ∨ k = 4 * i + 2 ∨ k = 4 * i + 3 := ⟨k / 4, by omega⟩
      · rw [e16, show (16 : ℕ) ^ i = 4 ^ i * 4 ^ i by rw [← mul_pow]; norm_num] at h
        rcases le_or_gt i (N + 2) with hij | hij
        · have hY := Nat.pow_le_pow_right (by norm_num : 0 < 4) hij
          have := Nat.mul_le_mul (show 4 ^ i + 1 ≤ a by omega) (show 4 ^ i + 2 ≤ b by omega)
          generalize 4 ^ i = Y at *; nlinarith
        · have hY := Nat.pow_le_pow_right (by norm_num : 0 < 4) hij
          rw [pow_succ] at hY
          have h2 : 8 * a ≤ 22 * 4 ^ (N + 2) := by omega
          have A := Nat.mul_le_mul h2 h2
          have B := Nat.mul_le_mul_left a (show 2 * b ≤ 3 * a by omega)
          have C := Nat.mul_le_mul hY hY
          generalize 4 ^ i = Y at *; generalize 4 ^ (N + 2) = X at *; nlinarith
      · rw [show 2 ^ (4 * i + 1) = 2 * 16 ^ i by rw [pow_succ, e16]; ring] at h
        have := m3 i; exact sp 3 Nat.prime_three (by omega) (by omega) (by rw [h]; exact Nat.dvd_of_mod_eq_zero (by omega))
      · rw [show 2 ^ (4 * i + 2) = 4 * 16 ^ i by rw [pow_add, e16]; ring] at h
        have := m5 i; exact sp 5 Nat.prime_five (by omega) (by omega) (by rw [h]; exact Nat.dvd_of_mod_eq_zero (by omega))
      · rw [show 2 ^ (4 * i + 3) = 8 * 16 ^ i by rw [pow_add, e16]; ring] at h
        have := m3 i; exact sp 3 Nat.prime_three (by omega) (by omega) (by rw [h]; exact Nat.dvd_of_mod_eq_zero (by omega))
    let w := a * b - 1; let x := Nat.log 2 w; let w' := w - 2 ^ x; let y := Nat.log 2 w'
    have hx1 : 2 ^ x ≤ w := Nat.pow_log_le_self 2 (by omega)
    have hx2 : w < 2 ^ (x + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) w
    have hw'0 : w' ≠ 0 := fun h0 => hno x (by omega)
    have hy1 : 2 ^ y ≤ w' := Nat.pow_log_le_self 2 hw'0
    have hy2 : w' < 2 ^ (y + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) w'
    have hyx : y < x := by_contra fun hc => by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.1 hc)
      rw [pow_succ] at hx2; omega
    have hP := two_carry a n ha ⟨4 * b, by rw [hn]; ring⟩ (by
      have := Nat.mul_le_mul_left a (show 11 * a + 1 ≤ 8 * b by omega)
      have := Nat.mul_le_mul_left a (show 2 * b ≤ 3 * a by omega)
      exact carry n (a ^ 2) 5 (by nlinarith) (by nlinarith))
    have hQ := two_carry b n hb ⟨4 * a, by rw [hn]; ring⟩ (by
      have := Nat.mul_le_mul_left b (show 5 * b + 1 ≤ 8 * a by omega)
      have := Nat.mul_le_mul_left b (show 4 * a + 1 ≤ 3 * b by omega)
      exact carry n (b ^ 2) 2 (by nlinarith) (by nlinarith))
    have hT : 2 ^ 4 ∣ (n + n).choose n := by
      have hn' : n = 4 * 2 ^ x + 4 * w' + 3 := by omega
      have hpa : 2 ^ (y + 1) ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hyx
      have eb1 : 2 ^ (y + 1) = 2 * 2 ^ y := by ring
      have eb3 : 2 ^ (y + 3) = 8 * 2 ^ y := by ring
      have ea3 : 2 ^ (x + 3) = 8 * 2 ^ x := by ring
      have hc4 : ({1, 2, y + 3, x + 3} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
        · omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have h := val_ge 2 n Nat.prime_two {1, 2, y + 3, x + 3} fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨le_rfl, carry n (2 ^ 1) (2 * 2 ^ x + 2 * w' + 1) (by omega) (by omega)⟩
        · exact ⟨by norm_num, carry n (2 ^ 2) (2 ^ x + w') (by omega) (by omega)⟩
        · refine ⟨by omega, ?_⟩
          have e2 : 2 ^ (y + 3) * 2 ^ (x - y - 1) = 4 * 2 ^ x := by
            rw [← pow_add, show y + 3 + (x - y - 1) = x + 2 by omega]; ring
          exact carry n (2 ^ (y + 3)) (2 ^ (x - y - 1)) (by rw [e2, eb3]; omega)
            (by rw [mul_add, mul_one, e2, eb3]; omega)
        · exact ⟨by omega, carry n (2 ^ (x + 3)) 0 (by rw [ea3]; omega) (by rw [ea3]; omega)⟩
      rwa [hc4] at h
    refine ⟨n, by omega, ?_⟩
    rw [show (n + 1) ^ 2 = 2 ^ 4 * (a ^ 2 * b ^ 2) by rw [hn]; ring]
    exact (Nat.Coprime.mul_right
      (Nat.Coprime.pow 4 2 ((Nat.coprime_primes Nat.prime_two ha).2 (by omega)))
      (Nat.Coprime.pow 4 2 ((Nat.coprime_primes Nat.prime_two hb).2 (by omega)))).mul_dvd_of_dvd_of_dvd hT
      ((Nat.Coprime.pow 2 2 ((Nat.coprime_primes ha hb).2 (by omega))).mul_dvd_of_dvd_of_dvd hP hQ)
