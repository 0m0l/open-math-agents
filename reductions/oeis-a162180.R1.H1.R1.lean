import OMAReductions.R_oeis_a162180_R1

/-!
# Reduction for `oeis-a162180.R1.H1` (Alternating divisor sequence returns from prime `p = m n + 1`)

Target (`OMA.R_oeis_a162180_R1.H1`):
  `∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧ ∀ i, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) → ∀ n, a n = 1 → Even (m n) → (m n + 1).Prime → ∃ j > n, a j = 1`

## Structural mechanism proved unconditionally here
Let `p = m n + 1` (odd prime since `Even (m n)`).
1. **`p ≥ 5` (`m_ge_four_of_even_a1`)**: `m 0 = 1, a 0 = 1` forces `m 1 = 2, a 1 = 2`, and `m` is
   strictly increasing (`a i ≥ 1`), so `a n = 1` and `Even (m n)` imply `n ≥ 2` and `m n ≥ 4`,
   hence `p ≥ 5` and `p % 6 ∈ {1, 5}`.
2. **All `p ≡ 5 (mod 6)` return in 4 steps (`return_mod6_five`)**:
   Starting from `prime_return_prefix` (`m (n+2) = 2*p, a (n+2) = 2`):
   - `n+3`: `m = 2*p + 2`, `3 ∣ m` → `a (n+3) = 3`.
   - `n+4`: `m = 2*p + 5`, `2 ∤ m`, `3 ∣ m` → `a (n+4) = 1`!
3. **All `p ≡ 7 (mod 12)` with `(p + 4).Prime` return in 10 steps (`return_mod12_seven_prime`)**:
   - `n+3`: `m = 2*p + 2`, `3 ∤ m`, `4 ∣ m` → `a (n+3) = 4`.
   - `n+4`: `m = 2*p + 6`, `3 ∤ m`, `2 ∣ m` → `a (n+4) = 2`.
   - `n+5`: `m = 2*(p + 4)`, `(p + 4).Prime` → `a (n+5) = p + 4`.
   - `n+6`: `m = 3*(p + 4)`, `(p + 4).Prime` → `a (n+6) = 3`.
   - `n+7`: `m = 3*p + 15`, `4 ∣ m` → `a (n+7) = 4`.
   - `n+8`: `m = 3*p + 19`, `3 ∤ m`, `2 ∣ m` → `a (n+8) = 2`.
   - `n+9`: `m = 3*p + 21`, `3 ∣ m` → `a (n+9) = 3`.
   - `n+10`: `m = 3*p + 24`, `2 ∤ m` → `a (n+10) = 1`!

## Remaining hypotheses
- `H1`: Prime `p = m n + 1 ≡ 1 (mod 12)`.
- `H2`: Prime `p = m n + 1 ≡ 7 (mod 12)` with `p + 4 = m n + 5` composite.
-/

namespace A162180R1H1Helpers

open OMA.S_oeis_a162180

theorem adj_eq_succ {M d e : ℕ} (h : AdjacentDivisors M d e) (hd1 : d + 1 ∣ M) :
    e = d + 1 := by
  have hge : d + 1 ≤ e := h.2.2.1
  by_contra hne
  have hlt : d + 1 < e := by omega
  exact h.2.2.2 ⟨d + 1, hd1, by omega, hlt⟩

theorem adj_up_2_4 {M e : ℕ} (h : AdjacentDivisors M 2 e) (h3 : ¬ 3 ∣ M) (h4 : 4 ∣ M) :
    e = 4 := by
  have hge : 3 ≤ e := h.2.2.1
  have hne3 : e ≠ 3 := fun he => h3 (he ▸ h.2.1)
  have hge4 : 4 ≤ e := by omega
  by_contra hne4
  exact h.2.2.2 ⟨4, h4, by omega, by omega⟩

theorem adj_down_3_1 {M d : ℕ} (h : AdjacentDivisors M d 3) (hM : M ≠ 0) (h2 : ¬ 2 ∣ M) :
    d = 1 := by
  have hd0 : d ≠ 0 := fun h0 => hM (zero_dvd_iff.mp (h0 ▸ h.1))
  have hd2 : d ≠ 2 := fun h2' => h2 (h2' ▸ h.1)
  have hlt : d < 3 := h.2.2.1
  omega

theorem adj_down_4_2 {M d : ℕ} (h : AdjacentDivisors M d 4) (h2 : 2 ∣ M) (h3 : ¬ 3 ∣ M) :
    d = 2 := by
  have hd3 : d ≠ 3 := fun h3' => h3 (h3' ▸ h.1)
  have hlt : d < 4 := h.2.2.1
  have hge2 : 2 ≤ d := by
    by_contra hlt2
    exact h.2.2.2 ⟨2, h2, by omega, by omega⟩
  omega

theorem adj_up_2_prime {q e : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (h : AdjacentDivisors (2 * q) 2 e) : e = q := by
  have hle : e ≤ q := by
    by_contra hgt
    exact h.2.2.2 ⟨q, dvd_mul_left q 2, hq2, by omega⟩
  obtain ⟨r, hr⟩ := h.2.1
  have hq_dvd : q ∣ e * r := hr ▸ dvd_mul_left q 2
  rcases hq.dvd_mul.mp hq_dvd with hqe | hqr
  · exact le_antisymm hle (Nat.le_of_dvd (by have := h.2.2.1; omega) hqe)
  · obtain ⟨s, hs⟩ := hqr
    have hcancel : 2 = e * s := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < q)
      calc
        2 * q = e * r := hr
        _ = (e * s) * q := by rw [hs]; ac_rfl
    have he2 : e ≤ 2 := Nat.le_of_dvd (by decide) ⟨s, hcancel⟩
    have := h.2.2.1
    omega

theorem adj_down_prime_3 {q d : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (h : AdjacentDivisors (3 * q) d q) : d = 3 := by
  have hge : 3 ≤ d := by
    by_contra hlt
    exact h.2.2.2 ⟨3, dvd_mul_right 3 q, by omega, hq3⟩
  obtain ⟨r, hr⟩ := h.1
  have hq_dvd : q ∣ d * r := hr ▸ dvd_mul_left q 3
  have hqr : q ∣ r := (hq.dvd_mul.mp hq_dvd).resolve_left
    (fun hqd => not_le_of_gt h.2.2.1 (Nat.le_of_dvd (by omega) hqd))
  obtain ⟨s, hs⟩ := hqr
  have hcancel : 3 = d * s := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < q)
    calc
      3 * q = d * r := hr
      _ = (d * s) * q := by rw [hs]; ac_rfl
  have hd3 : d ≤ 3 := Nat.le_of_dvd (by decide) ⟨s, hcancel⟩
  omega

theorem even_index_of_a_eq_one {m a : ℕ → ℕ}
    (h : m 0 = 1 ∧ a 0 = 1 ∧
      ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1)))
    {n : ℕ} (ha : a n = 1) : n % 2 = 0 := by
  by_contra hne
  have hstep := (h.2.2 n).2
  rw [DivisorStep, if_neg hne, ha] at hstep
  have hzero : a (n + 1) = 0 := by have := hstep.2.2.1; omega
  have hmod : m (n + 1) ≠ 0 := by rw [(h.2.2 n).1, ha]; omega
  exact hmod (by simpa [hzero] using hstep.1)

theorem a_pos_and_m_ge {m a : ℕ → ℕ}
    (h : m 0 = 1 ∧ a 0 = 1 ∧
      ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) :
    ∀ i, 0 < a i ∧ i + 1 ≤ m i := by
  intro i
  induction i with
  | zero => rw [h.1, h.2.1]; omega
  | succ k ih =>
    have hstep := (h.2.2 k).2
    have hm_succ : m (k + 1) = m k + a k := (h.2.2 k).1
    have hmod_pos : 0 < m (k + 1) := by omega
    have ha_pos : 0 < a (k + 1) := by
      by_cases he : k % 2 = 0
      · rw [DivisorStep, if_pos he] at hstep
        have := hstep.2.2.1
        omega
      · rw [DivisorStep, if_neg he] at hstep
        by_contra hz
        have h0 : a (k + 1) = 0 := by omega
        have := zero_dvd_iff.mp (h0 ▸ hstep.1)
        omega
    exact ⟨ha_pos, by omega⟩

theorem m_ge_four_of_even_a1 {m a : ℕ → ℕ}
    (h : m 0 = 1 ∧ a 0 = 1 ∧
      ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1)))
    {n : ℕ} (ha : a n = 1) (he : Even (m n)) : 4 ≤ m n := by
  have hn_even : n % 2 = 0 := even_index_of_a_eq_one h ha
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [h.1] at he
    obtain ⟨k, hk⟩ := he
    omega
  have hn2 : 2 ≤ n := by omega
  have hm1 : m 1 = 2 := by rw [(h.2.2 0).1, h.1, h.2.1]
  have ha1 : a 1 = 2 := by
    have hs := (h.2.2 0).2
    rw [DivisorStep, if_pos rfl, hm1, h.2.1] at hs
    exact adj_eq_succ hs dvd_rfl
  have hm2 : m 2 = 4 := by rw [(h.2.2 1).1, hm1, ha1]
  have hmono : ∀ i j, i ≤ j → m i ≤ m j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have := (h.2.2 k).1
      omega
  have := hmono 2 n hn2
  omega

theorem return_mod6_five {m a : ℕ → ℕ}
    (h : m 0 = 1 ∧ a 0 = 1 ∧
      ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1)))
    {n : ℕ} (ha : a n = 1) (he : Even (m n)) (hp : (m n + 1).Prime)
    (hmod : (m n + 1) % 6 = 5) : a (n + 4) = 1 := by
  have hn := even_index_of_a_eq_one h ha
  obtain ⟨_, hm2, ha2⟩ := OMA.R_oeis_a162180_R1.prime_return_prefix h ha he hp
  set p := m n + 1
  have hm3 : m (n + 3) = 2 * p + 2 := by rw [(h.2.2 (n + 2)).1, hm2, ha2]
  have hs2 : AdjacentDivisors (2 * p + 2) 2 (a (n + 3)) := by
    simpa [DivisorStep, show (n + 2) % 2 = 0 by omega, hm3, ha2] using (h.2.2 (n + 2)).2
  have ha3 : a (n + 3) = 3 := adj_eq_succ hs2 ⟨(2 * p + 2) / 3, by omega⟩
  have hm4 : m (n + 4) = 2 * p + 5 := by rw [(h.2.2 (n + 3)).1, hm3, ha3]
  have hs3 : AdjacentDivisors (2 * p + 5) (a (n + 4)) 3 := by
    simpa [DivisorStep, show (n + 3) % 2 ≠ 0 by omega, hm4, ha3] using (h.2.2 (n + 3)).2
  exact adj_down_3_1 hs3 (by omega) (by omega)

theorem return_mod12_seven_prime {m a : ℕ → ℕ}
    (h : m 0 = 1 ∧ a 0 = 1 ∧
      ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1)))
    {n : ℕ} (ha : a n = 1) (he : Even (m n)) (hp : (m n + 1).Prime)
    (hmod : (m n + 1) % 12 = 7) (hp4 : (m n + 5).Prime) : a (n + 10) = 1 := by
  have hn := even_index_of_a_eq_one h ha
  obtain ⟨_, hm2, ha2⟩ := OMA.R_oeis_a162180_R1.prime_return_prefix h ha he hp
  set p := m n + 1
  have hp4' : (p + 4).Prime := by simpa [p, show m n + 1 + 4 = m n + 5 by omega] using hp4
  have hp_ge7 : 7 ≤ p := by omega
  have hm3 : m (n + 3) = 2 * p + 2 := by rw [(h.2.2 (n + 2)).1, hm2, ha2]
  have hs2 : AdjacentDivisors (2 * p + 2) 2 (a (n + 3)) := by
    simpa [DivisorStep, show (n + 2) % 2 = 0 by omega, hm3, ha2] using (h.2.2 (n + 2)).2
  have ha3 : a (n + 3) = 4 := adj_up_2_4 hs2 (by omega) ⟨(2 * p + 2) / 4, by omega⟩
  have hm4 : m (n + 4) = 2 * p + 6 := by rw [(h.2.2 (n + 3)).1, hm3, ha3]
  have hs3 : AdjacentDivisors (2 * p + 6) (a (n + 4)) 4 := by
    simpa [DivisorStep, show (n + 3) % 2 ≠ 0 by omega, hm4, ha3] using (h.2.2 (n + 3)).2
  have ha4 : a (n + 4) = 2 := adj_down_4_2 hs3 ⟨p + 3, by omega⟩ (by omega)
  have hm5 : m (n + 5) = 2 * (p + 4) := by rw [(h.2.2 (n + 4)).1, hm4, ha4]; omega
  have hs4 : AdjacentDivisors (2 * (p + 4)) 2 (a (n + 5)) := by
    simpa [DivisorStep, show (n + 4) % 2 = 0 by omega, hm5, ha4] using (h.2.2 (n + 4)).2
  have ha5 : a (n + 5) = p + 4 := adj_up_2_prime hp4' (by omega) hs4
  have hm6 : m (n + 6) = 3 * (p + 4) := by rw [(h.2.2 (n + 5)).1, hm5, ha5]; omega
  have hs5 : AdjacentDivisors (3 * (p + 4)) (a (n + 6)) (p + 4) := by
    simpa [DivisorStep, show (n + 5) % 2 ≠ 0 by omega, hm6, ha5] using (h.2.2 (n + 5)).2
  have ha6 : a (n + 6) = 3 := adj_down_prime_3 hp4' (by omega) hs5
  have hm7 : m (n + 7) = 3 * p + 15 := by rw [(h.2.2 (n + 6)).1, hm6, ha6]; omega
  have hs6 : AdjacentDivisors (3 * p + 15) 3 (a (n + 7)) := by
    simpa [DivisorStep, show (n + 6) % 2 = 0 by omega, hm7, ha6] using (h.2.2 (n + 6)).2
  have ha7 : a (n + 7) = 4 := adj_eq_succ hs6 ⟨(3 * p + 15) / 4, by omega⟩
  have hm8 : m (n + 8) = 3 * p + 19 := by rw [(h.2.2 (n + 7)).1, hm7, ha7]
  have hs7 : AdjacentDivisors (3 * p + 19) (a (n + 8)) 4 := by
    simpa [DivisorStep, show (n + 7) % 2 ≠ 0 by omega, hm8, ha7] using (h.2.2 (n + 7)).2
  have ha8 : a (n + 8) = 2 := adj_down_4_2 hs7 ⟨(3 * p + 19) / 2, by omega⟩ (by omega)
  have hm9 : m (n + 9) = 3 * p + 21 := by rw [(h.2.2 (n + 8)).1, hm8, ha8]
  have hs8 : AdjacentDivisors (3 * p + 21) 2 (a (n + 9)) := by
    simpa [DivisorStep, show (n + 8) % 2 = 0 by omega, hm9, ha8] using (h.2.2 (n + 8)).2
  have ha9 : a (n + 9) = 3 := adj_eq_succ hs8 ⟨p + 7, by omega⟩
  have hm10 : m (n + 10) = 3 * p + 24 := by rw [(h.2.2 (n + 9)).1, hm9, ha9]
  have hs9 : AdjacentDivisors (3 * p + 24) (a (n + 10)) 3 := by
    simpa [DivisorStep, show (n + 9) % 2 ≠ 0 by omega, hm10, ha9] using (h.2.2 (n + 9)).2
  exact adj_down_3_1 hs9 (by omega) (by omega)

end A162180R1H1Helpers

namespace OMA.R_oeis_a162180_R1_H1_R1

open OMA.S_oeis_a162180

/-- Prime `p = m n + 1 ≡ 1 (mod 12)` branch. -/
def H1 : Prop :=
  ∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) →
    ∀ n : ℕ, a n = 1 → Even (m n) → (m n + 1).Prime → (m n + 1) % 12 = 1 →
    ∃ j : ℕ, n < j ∧ a j = 1

/-- Prime `p = m n + 1 ≡ 7 (mod 12)` branch with `p + 4 = m n + 5` composite. -/
def H2 : Prop :=
  ∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) →
    ∀ n : ℕ, a n = 1 → Even (m n) → (m n + 1).Prime → (m n + 1) % 12 = 7 →
    ¬ (m n + 5).Prime →
    ∃ j : ℕ, n < j ∧ a j = 1

theorem main : H1 → H2 → OMA.R_oeis_a162180_R1.H1 := by
  intro h1 h2 m a h n ha he hp
  have hm4 : 4 ≤ m n := A162180R1H1Helpers.m_ge_four_of_even_a1 h ha he
  have hnot2 : ¬ 2 ∣ m n + 1 := by
    obtain ⟨k, hk⟩ := he
    omega
  have hnot3 : ¬ 3 ∣ m n + 1 := by
    intro h3
    rcases (Nat.dvd_prime hp).mp h3 with h31 | h3p <;> omega
  by_cases hmod6 : (m n + 1) % 6 = 5
  · exact ⟨n + 4, by omega, A162180R1H1Helpers.return_mod6_five h ha he hp hmod6⟩
  · have hmod12 : (m n + 1) % 12 = 1 ∨ (m n + 1) % 12 = 7 := by
      rw [Nat.dvd_iff_mod_eq_zero] at hnot2 hnot3
      have hr : (m n + 1) % 12 < 12 := Nat.mod_lt _ (by decide)
      have hr2 : ((m n + 1) % 12) % 2 ≠ 0 := by
        rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 12)]
      have hr3 : ((m n + 1) % 12) % 3 ≠ 0 := by
        rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)]
      have hr6 : ((m n + 1) % 12) % 6 ≠ 5 := by
        rwa [Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 12)]
      generalize heq : (m n + 1) % 12 = r at hr hr2 hr3 hr6 ⊢
      interval_cases r <;> omega
    rcases hmod12 with h12_1 | h12_7
    · exact h1 m a h n ha he hp h12_1
    · by_cases hp4 : (m n + 5).Prime
      · exact ⟨n + 10, by omega,
          A162180R1H1Helpers.return_mod12_seven_prime h ha he hp h12_7 hp4⟩
      · exact h2 m a h n ha he hp h12_7 hp4

end OMA.R_oeis_a162180_R1_H1_R1
