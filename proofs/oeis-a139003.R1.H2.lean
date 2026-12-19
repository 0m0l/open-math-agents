import OMAReductions.R_oeis_a139003_R1

-- Step oeis-a139003.R1.H2: hypothesis H2 of reduction oeis-a139003.R1
-- Credit: @koolkao
-- H2 := ∀ n : ℕ, 2 ≤ n → ∃ threshold : ℕ, ∀ start : ℕ, threshold ≤ start →     ∃ m j : ℕ, start ≤ m ∧ m ≤ 2 * start ∧       n ^ (2 ^ j) ≤ m.factorial ∧ m.factorial < (n + 1) ^ (2 ^ j)
--
-- Proof (natural numbers only). Let C = n^(2n) and take threshold 2C^3 + 1. For s ≥ threshold:
--  (1) s! ≥ (s/2)^(s - s/2) ≥ C^(3(s - s/2)) ≥ C^s = n^(2sn).
--  (2) Let j be least with s! ≤ n^(2^j) =: A. Then 2^j ≥ 2sn by (1), so j ≥ 1, and by minimality
--      A = (n^(2^(j-1)))^2 < (s!)^2 ≤ (2s)!.
--  (3) Let m ≥ s be least with A ≤ m!. Then m ≤ 2s. If m = s then m! = A. Otherwise (m-1)! < A,
--      so m! < m A ≤ 2s A.
--  (4) Bernoulli: n^k (n + k) ≤ (n+1)^k n; with k = 2^j ≥ 2sn this gives (2s+1) A ≤ (n+1)^(2^j).
-- Hence A ≤ m! < (n+1)^(2^j) with s ≤ m ≤ 2s.

lemma OMA.a139003_bernoulli (n k : ℕ) : n ^ k * (n + k) ≤ (n + 1) ^ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (n + 1) * (n ^ k * (n + k)) = n ^ (k + 1) * (n + (k + 1)) + n ^ k * k := by ring
    calc n ^ (k + 1) * (n + (k + 1))
        ≤ n ^ (k + 1) * (n + (k + 1)) + n ^ k * k := Nat.le_add_right _ _
      _ = (n + 1) * (n ^ k * (n + k)) := h1.symm
      _ ≤ (n + 1) * ((n + 1) ^ k * n) := Nat.mul_le_mul_left _ ih
      _ = (n + 1) ^ (k + 1) * n := by ring

theorem OMA.solution : OMA.R_oeis_a139003_R1.H2 := by
  unfold OMA.R_oeis_a139003_R1.H2
  intro n hn
  refine ⟨2 * (n ^ (2 * n)) ^ 3 + 1, ?_⟩
  intro s hs
  obtain ⟨C, hC⟩ : ∃ C, C = n ^ (2 * n) := ⟨_, rfl⟩
  rw [← hC] at hs
  have hn0 : 0 < n := by omega
  have hC1 : 1 ≤ C := by rw [hC]; exact Nat.one_le_pow _ _ hn0
  have hs1 : 1 ≤ s := by omega
  -- (1) s! ≥ n^(2sn)
  have hfac : n ^ (2 * s * n) ≤ s.factorial := by
    have h1 : (s / 2).factorial * (s / 2) ^ (s - s / 2) ≤ s.factorial :=
      Nat.factorial_mul_pow_sub_le_factorial (Nat.div_le_self s 2)
    have h2 : (s / 2) ^ (s - s / 2) ≤ s.factorial :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)) h1
    have h3 : C ^ 3 ≤ s / 2 := by omega
    have h4 : (C ^ 3) ^ (s - s / 2) ≤ (s / 2) ^ (s - s / 2) := Nat.pow_le_pow_left h3 _
    have h5 : C ^ s ≤ (C ^ 3) ^ (s - s / 2) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hC1 (by omega)
    have h6 : n ^ (2 * s * n) = C ^ s := by
      rw [hC, ← pow_mul]
      congr 1
      ring
    rw [h6]
    exact le_trans h5 (le_trans h4 h2)
  -- (2) the least j with s! ≤ n^(2^j)
  have hex : ∃ j : ℕ, s.factorial ≤ n ^ (2 ^ j) := by
    refine ⟨s.factorial, ?_⟩
    calc s.factorial ≤ 2 ^ s.factorial := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (2 ^ s.factorial) := Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le
      _ ≤ n ^ (2 ^ s.factorial) := Nat.pow_le_pow_left hn _
  obtain ⟨j, hj, hjmin⟩ : ∃ j, s.factorial ≤ n ^ (2 ^ j) ∧
      ∀ i < j, ¬ s.factorial ≤ n ^ (2 ^ i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hk : 2 * s * n ≤ 2 ^ j :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < n)).mp (le_trans hfac hj)
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0] at hk
      have h4 : 2 * 1 * 2 ≤ 2 * s * n := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs1) hn
      have h1 : (2 : ℕ) ^ 0 = 1 := pow_zero 2
      omega
    · exact hpos
  have hprev : n ^ (2 ^ (j - 1)) < s.factorial :=
    Nat.lt_of_not_le (hjmin (j - 1) (by omega))
  have hA : n ^ (2 ^ j) < s.factorial * s.factorial := by
    have e : n ^ (2 ^ j) = n ^ (2 ^ (j - 1)) * n ^ (2 ^ (j - 1)) := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [pow_succ', two_mul, pow_add]
    rw [e]
    exact Nat.mul_lt_mul'' hprev hprev
  have h2s : s.factorial * s.factorial ≤ (2 * s).factorial := by
    have h := Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add s s)
    rwa [← two_mul] at h
  -- (3) the least m ≥ s with n^(2^j) ≤ m!
  have hex2 : ∃ m, s ≤ m ∧ n ^ (2 ^ j) ≤ m.factorial :=
    ⟨2 * s, by omega, le_trans hA.le h2s⟩
  obtain ⟨m, ⟨hsm, hmA⟩, hmin⟩ : ∃ m, (s ≤ m ∧ n ^ (2 ^ j) ≤ m.factorial) ∧
      ∀ i < m, ¬ (s ≤ i ∧ n ^ (2 ^ j) ≤ i.factorial) :=
    ⟨Nat.find hex2, Nat.find_spec hex2, fun i hi => Nat.find_min hex2 hi⟩
  have hm2 : m ≤ 2 * s := by
    by_contra h
    exact hmin (2 * s) (by omega) ⟨by omega, le_trans hA.le h2s⟩
  refine ⟨m, j, hsm, hm2, hmA, ?_⟩
  -- (4) (2s+1) n^(2^j) ≤ (n+1)^(2^j)
  have hkey : (2 * s + 1) * n ^ (2 ^ j) ≤ (n + 1) ^ (2 ^ j) := by
    have h1 : n ^ (2 ^ j) * (n + 2 * s * n) ≤ (n + 1) ^ (2 ^ j) * n :=
      le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hk n))
        (OMA.a139003_bernoulli n (2 ^ j))
    have h2 : n ^ (2 ^ j) * (n + 2 * s * n) = (2 * s + 1) * n ^ (2 ^ j) * n := by ring
    rw [h2] at h1
    exact Nat.le_of_mul_le_mul_right h1 hn0
  have hpos : 0 < n ^ (2 ^ j) := pow_pos hn0 _
  have h2sA : 0 < 2 * s * n ^ (2 ^ j) := Nat.mul_pos (by omega) hpos
  rcases Nat.eq_or_lt_of_le hsm with heq | hlt
  · rw [← heq]
    calc s.factorial ≤ n ^ (2 ^ j) := hj
      _ < (2 * s + 1) * n ^ (2 ^ j) := by nlinarith
      _ ≤ (n + 1) ^ (2 ^ j) := hkey
  · have hm1 : ¬ (s ≤ m - 1 ∧ n ^ (2 ^ j) ≤ (m - 1).factorial) := hmin (m - 1) (by omega)
    have hlt2 : (m - 1).factorial < n ^ (2 ^ j) := by
      by_contra h
      exact hm1 ⟨by omega, Nat.le_of_not_lt h⟩
    have hmf : m.factorial = m * (m - 1).factorial := by
      obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      simp [Nat.factorial_succ]
    rw [hmf]
    calc m * (m - 1).factorial ≤ (2 * s) * (m - 1).factorial := Nat.mul_le_mul_right _ hm2
      _ ≤ (2 * s) * n ^ (2 ^ j) := Nat.mul_le_mul_left _ hlt2.le
      _ < (2 * s + 1) * n ^ (2 ^ j) := by nlinarith
      _ ≤ (n + 1) ^ (2 ^ j) := hkey
