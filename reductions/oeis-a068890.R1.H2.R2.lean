import OMAReductions.R_oeis_a068890_R1

-- Reduction oeis-a068890.R1.H2.R2 of step oeis-a068890.R1.H2
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Reduction of `oeis-a068890.R1.H2` via last-three-digit mod-200 constraints

For every exponent `n ≥ 5` and odd base `m ≥ 3`, we have `m ^ n ≥ 243 ≥ 100`. Alternating parity
of the last three decimal digits forces the units digit to be odd, the tens digit even, and the
hundreds digit odd, which restricts `m ^ n % 200` to odd residues with `100 ≤ m ^ n % 200` and
`(m ^ n % 200) % 20 < 10` (eliminating 75% of odd residues modulo 200).

Moreover, when `n` is even (`n ≥ 6`), `m ^ n` is an odd square, so `m ^ n % 8 = 1`, which leaves
only `{105, 121, 129, 145, 161, 169, 185}` modulo `200`. None of these is divisible by `25`, so
`5 ∣ m` (which forces `25 ∣ m ^ n`) is completely eliminated, and `5 ∤ m` further removes
`105, 145, 185`, leaving only `{121, 129, 161, 169}` (98% of residues modulo 200 eliminated).

Since `{n | n < 5}` is finite, finiteness of `oeis-a068890.R1.H2` reduces to:
* `H1`: Even exponents `n ≥ 6` with `¬ 5 ∣ m` and `m ^ n % 200 ∈ {121, 129, 161, 169}`.
* `H2`: Odd exponents `n ≥ 5` with `100 ≤ m ^ n % 200` and `(m ^ n % 200) % 20 < 10`.
-/

namespace OMA.R_oeis_a068890_R1_H2_R2

open OMA.S_oeis_a068890

/-- Even-exponent odd-base sub-branch: `n ≥ 6` even, `m ≥ 3` odd, `¬ 5 ∣ m`, `m ^ n % 200 ∈ {121, 129, 161, 169}`. -/
def H1 : Prop :=
  Set.Finite {n : ℕ | 6 ≤ n ∧ Even n ∧ ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ ¬ 5 ∣ m ∧
    (m ^ n % 200 = 121 ∨ m ^ n % 200 = 129 ∨ m ^ n % 200 = 161 ∨ m ^ n % 200 = 169) ∧
    DigitsAlternateParity (m ^ n)}

/-- Odd-exponent odd-base sub-branch: `n ≥ 5` odd, `m ≥ 3` odd, `100 ≤ m ^ n % 200` and `(m ^ n % 200) % 20 < 10`. -/
def H2 : Prop :=
  Set.Finite {n : ℕ | 5 ≤ n ∧ Odd n ∧ ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧
    100 ≤ m ^ n % 200 ∧ (m ^ n % 200) % 20 < 10 ∧ DigitsAlternateParity (m ^ n)}

lemma last_three_digits_alt {x : ℕ} (hx : 100 ≤ x) (h : DigitsAlternateParity x) :
    x % 2 ≠ (x / 10) % 2 ∧ (x / 10) % 2 ≠ (x / 100) % 2 := by
  have hd : Nat.digits 10 x =
      [x % 10, (x / 10) % 10, (x / 100) % 10] ++ Nat.digits 10 (x / 1000) := by
    rw [Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega)]
    have h1 : x / 10 / 10 = x / 100 := by omega
    have h2 : x / 100 / 10 = x / 1000 := by omega
    rw [h1, h2]
    rfl
  constructor
  · have h01 : Nat.digits 10 x = [] ++ [x % 10, (x / 10) % 10] ++
        ([(x / 100) % 10] ++ Nat.digits 10 (x / 1000)) := by
      simpa using hd
    have hne := h [] _ (x % 10) ((x / 10) % 10) h01
    rwa [Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 10),
      Nat.mod_mod_of_dvd (x / 10) (by norm_num : 2 ∣ 10)] at hne
  · have h12 : Nat.digits 10 x = [x % 10] ++ [(x / 10) % 10, (x / 100) % 10] ++
        Nat.digits 10 (x / 1000) := by
      simpa using hd
    have hne := h [x % 10] _ ((x / 10) % 10) ((x / 100) % 10) h12
    rwa [Nat.mod_mod_of_dvd (x / 10) (by norm_num : 2 ∣ 10),
      Nat.mod_mod_of_dvd (x / 100) (by norm_num : 2 ∣ 10)] at hne

lemma mod200_of_odd_alt {x : ℕ} (hodd : x % 2 = 1)
    (h01 : x % 2 ≠ (x / 10) % 2) (h12 : (x / 10) % 2 ≠ (x / 100) % 2) :
    100 ≤ x % 200 ∧ (x % 200) % 20 < 10 := by
  have hd10 : x / 10 = 20 * (x / 200) + (x % 200) / 10 := by omega
  have hd100 : x / 100 = 2 * (x / 200) + (x % 200) / 100 := by omega
  have h10 : ((x % 200) / 10) % 2 = 0 := by rw [hd10] at h01; omega
  have h100 : ((x % 200) / 100) % 2 = 1 := by rw [hd10, hd100] at h12; omega
  omega

lemma odd_sq_mod8 (a : ℕ) (ha : Odd a) : a ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := ha
  have h : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  have hev : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j * (j + j + 1), by ring⟩
    · exact ⟨(2 * j + 1) * (j + 1), by ring⟩
  obtain ⟨t, ht⟩ := hev
  rw [h, ht]
  omega

lemma mod200_of_odd_sq_alt {x : ℕ} (h8 : x % 8 = 1)
    (h100 : 100 ≤ x % 200) (h20 : (x % 200) % 20 < 10) :
    x % 200 = 105 ∨ x % 200 = 121 ∨ x % 200 = 129 ∨
    x % 200 = 145 ∨ x % 200 = 161 ∨ x % 200 = 169 ∨ x % 200 = 185 := by
  have hr : x % 200 < 200 := Nat.mod_lt x (by decide)
  have hq8 : (x % 200) % 8 = 1 := by omega
  set k := (x % 200 - 105) / 8
  have hk : k < 12 := by omega
  have hkeq : x % 200 = 8 * k + 105 := by omega
  rw [hkeq] at h20 ⊢
  interval_cases k <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a068890_R1.H2 := by
  intro h1 h2
  have hsub : {n : ℕ | 4 ≤ n ∧ ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧
      m ^ n % 20 < 10 ∧ DigitsAlternateParity (m ^ n)} ⊆
      {n : ℕ | n < 5} ∪
      {n : ℕ | 6 ≤ n ∧ Even n ∧ ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ ¬ 5 ∣ m ∧
        (m ^ n % 200 = 121 ∨ m ^ n % 200 = 129 ∨ m ^ n % 200 = 161 ∨ m ^ n % 200 = 169) ∧
        DigitsAlternateParity (m ^ n)} ∪
      {n : ℕ | 5 ≤ n ∧ Odd n ∧ ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧
        100 ≤ m ^ n % 200 ∧ (m ^ n % 200) % 20 < 10 ∧ DigitsAlternateParity (m ^ n)} := by
    intro n hn
    by_cases hn5 : n < 5
    · left; left; exact hn5
    · obtain ⟨_, m, hm3, hodd, _, halt⟩ := hn
      have hn5' : 5 ≤ n := by omega
      have hge243 : 243 ≤ m ^ n := by
        calc 243 = 3 ^ 5 := by norm_num
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn5'
          _ ≤ m ^ n := Nat.pow_le_pow_left hm3 n
      have hodd_pow : m ^ n % 2 = 1 := Nat.odd_iff.mp hodd.pow
      obtain ⟨h01, h12⟩ := last_three_digits_alt (by omega) halt
      obtain ⟨h100, h20⟩ := mod200_of_odd_alt hodd_pow h01 h12
      rcases Nat.even_or_odd n with hne | hno
      · left; right
        have hn6 : 6 ≤ n := by
          obtain ⟨j, rfl⟩ := hne
          omega
        have hsq : ∃ a : ℕ, Odd a ∧ m ^ n = a ^ 2 := by
          obtain ⟨j, rfl⟩ := hne
          refine ⟨m ^ j, hodd.pow, ?_⟩
          rw [← pow_mul, show j * 2 = j + j by omega]
        obtain ⟨a, ha_odd, ha⟩ := hsq
        have h8 : m ^ n % 8 = 1 := by rw [ha]; exact odd_sq_mod8 a ha_odd
        have h7 := mod200_of_odd_sq_alt h8 h100 h20
        have hnd5 : ¬ 5 ∣ m := by
          intro h5m
          have h25 : 25 ∣ m ^ n := by
            have h1 : 5 ^ 2 ∣ m ^ n :=
              dvd_trans (Nat.pow_dvd_pow 5 (by omega : 2 ≤ n)) (pow_dvd_pow_of_dvd h5m n)
            simpa using h1
          have h25m : m ^ n % 25 = 0 := Nat.mod_eq_zero_of_dvd h25
          omega
        have h5ne : m ^ n % 5 ≠ 0 := by
          intro h5
          have hd5 : 5 ∣ m ^ n := Nat.dvd_of_mod_eq_zero h5
          exact hnd5 (Nat.Prime.dvd_of_dvd_pow (by decide) hd5)
        have h4 : m ^ n % 200 = 121 ∨ m ^ n % 200 = 129 ∨
            m ^ n % 200 = 161 ∨ m ^ n % 200 = 169 := by
          rcases h7 with h | h | h | h | h | h | h
          · omega
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · omega
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · omega
        exact ⟨hn6, hne, m, hm3, hodd, hnd5, h4, halt⟩
      · right
        exact ⟨hn5', hno, m, hm3, hodd, h100, h20, halt⟩
  exact (((Set.finite_lt_nat 5).union h1).union h2).subset hsub

end OMA.R_oeis_a068890_R1_H2_R2
