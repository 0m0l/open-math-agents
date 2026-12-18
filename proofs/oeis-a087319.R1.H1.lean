import OMAReductions.R_oeis_a087319_R1

-- Step oeis-a087319.R1.H1
/-! `n = 27`: for `k ≥ 1` put `x = 3^k`, so `27^k + 1 = x^3 + 1 = (x + 1)(x(x-1) + 1)` has the five
distinct divisors `1 < 2 < x + 1 < x(x-1) + 1 < x^3 + 1`, hence `τ ≥ 5 > 4 = τ 27`.
`n = 45`: for `k ≥ 1`, `45^k + 1 ≡ 2 (mod 4)`, so `45^k + 1 = 2m` with `m` odd and
`τ(45^k + 1) = 2 τ(m)`; `τ = 6` would force `τ(m) = 3`, i.e. `m = p^2` (`p = minFac m`), but
`m ≡ 2 (mod 3)` is not a square mod 3. `k = 0` gives `τ 2 = 2`. -/

theorem OMA.solution : OMA.R_oeis_a087319_R1.H1 := by
  intro n hn k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  simp only [OMA.S_oeis_a087319.tau]
  rcases hn with rfl | rfl
  · rw [show (Nat.divisors 27).card = 4 by decide]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · have key : ∀ x : ℕ, 1 ≤ x → (x + 1) * (x * (x - 1) + 1) = x ^ 3 + 1 := by
        intro x hx
        obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      have hx3 : 3 ≤ 3 ^ k := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hodd : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      have h27 : 27 ^ k = (3 ^ k) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h27]
      generalize 3 ^ k = x at hx3 hodd
      have hk3 : x ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hodd]
      have hkey := key x (by omega)
      have a1 : x * 2 ≤ x * (x - 1) := Nat.mul_le_mul_left _ (by omega)
      have a2 : x * (x - 1) ≤ x * x := Nat.mul_le_mul_left _ (by omega)
      have a3 : x * x < x ^ 3 := by
        have : x * x * 1 < x * x * x := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        simpa [pow_succ, pow_two] using this
      have hsub : ({1, 2, x + 1, x * (x - 1) + 1, x ^ 3 + 1} : Finset ℕ) ⊆
          (x ^ 3 + 1).divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [Nat.mem_divisors]
        refine ⟨?_, by positivity⟩
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact one_dvd _
        · exact Nat.dvd_of_mod_eq_zero (by omega)
        · exact ⟨x * (x - 1) + 1, hkey.symm⟩
        · exact ⟨x + 1, by rw [mul_comm]; exact hkey.symm⟩
        · exact dvd_refl _
      have hcard := Finset.card_le_card hsub
      generalize x * (x - 1) = u at *
      generalize x ^ 3 = v at *
      intro h
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_singleton] at hcard
      omega
  · rw [show (Nat.divisors 45).card = 6 by decide]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · intro hcard
      have h4 : (45 ^ k + 1) % 4 = 2 := by rw [Nat.add_mod, Nat.pow_mod]; norm_num
      have h3 : 45 ^ k % 3 = 0 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ, Nat.mul_mod]; norm_num
      have h45 : 45 ≤ 45 ^ k := Nat.le_self_pow (by omega) 45
      obtain ⟨m, hm⟩ : ∃ m, 45 ^ k + 1 = 2 * m := ⟨(45 ^ k + 1) / 2, by omega⟩
      have hmodd : m % 2 = 1 := by omega
      have hm3 : m % 3 = 2 := by omega
      have hm1 : 1 < m := by omega
      rw [hm] at hcard
      have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hmodd)
      rw [Nat.Coprime.card_divisors_mul hcop, show (Nat.divisors 2).card = 2 by decide] at hcard
      have h3' : m.divisors.card = 3 := by omega
      have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hpm : m.minFac ∣ m := Nat.minFac_dvd m
      have hp2 := hp.two_le
      have hpne : m.minFac ≠ m := by
        intro h
        rw [← h, hp.divisors, Finset.card_pair (by omega)] at h3'
        omega
      have hple : m.minFac ≤ m := Nat.minFac_le (by omega)
      have hsub : ({1, m.minFac, m} : Finset ℕ) ⊆ m.divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [Nat.mem_divisors]
        rcases hd with rfl | rfl | rfl
        · exact ⟨one_dvd _, by omega⟩
        · exact ⟨hpm, by omega⟩
        · exact ⟨dvd_refl _, by omega⟩
      have hc3 : ({1, m.minFac, m} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hq : m / m.minFac ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hpm, by omega⟩
      rw [← heq] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hmul := Nat.div_mul_cancel hpm
      have hlt : m / m.minFac < m := Nat.div_lt_self (by omega) (by omega)
      rcases hq with h | h | h
      · rw [h, one_mul] at hmul; exact hpne hmul
      · rw [h] at hmul
        have hmod : m.minFac * m.minFac % 3 = (m.minFac % 3) * (m.minFac % 3) % 3 := Nat.mul_mod _ _ _
        have hr := Nat.mod_lt m.minFac (show 0 < 3 by norm_num)
        rw [hmul] at hmod
        interval_cases hr3 : m.minFac % 3 <;> omega
      · omega
