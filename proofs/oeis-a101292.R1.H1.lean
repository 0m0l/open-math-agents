import OMAReductions.R_oeis_a101292_R1

-- Step H1 of reduction oeis-a101292.R1.
-- Credit: @divmxnd0x
-- Elementary argument (no linear forms in logarithms). Put T = n (n + 1) / 2.
-- 1. F_{6j} = F_{2j} (L_{2j} - 1) (L_{2j} + 1) divides n! as soon as L_{2j} + 1 ≤ n, and j can be chosen with
--    F_{6j} > 3 T. Modulo F_k with k even every Fibonacci number is ± a Fibonacci number of smaller index, so
--    F_m = n! + T forces T = F_i for some i with the parity of m.
-- 2. Then n! = F_m - F_i is F_x L_y with 0 < x ≤ m. Since 8 never divides L_y, and 2^(J+3) | F_x forces 6·2^J | x,
--    the power of 2 in n! makes m exponentially large in n, while F_m ≤ 2 n! makes m about n log n.

namespace OMA.FacTri

open Nat

/-- Lucas numbers as integers. -/
def L (y : ℕ) : ℤ := 2 * (Nat.fib (y + 1) : ℤ) - Nat.fib y

/-- Cassini for a pair of consecutive Fibonacci numbers. -/
theorem cas (k : ℕ) :
    ((Nat.fib (k + 1) : ℤ)) ^ 2 - (Nat.fib (k + 1) : ℤ) * Nat.fib k - (Nat.fib k : ℤ) ^ 2 = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (Nat.fib (k + 1 + 1) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast Nat.fib_add_two
    have h2 : (-1 : ℤ) ^ (k + 1) = -(-1) ^ k := by rw [pow_succ]; ring
    rw [h, h2, ← ih]; ring

theorem fadd (m k : ℕ) :
    (Nat.fib (m + k) : ℤ) = Nat.fib m * (Nat.fib (k + 1) - Nat.fib k) + Nat.fib (m + 1) * Nat.fib k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have h1 := ih (m + 1)
    have e : m + (k + 1) = m + 1 + k := by ring
    rw [e, h1]
    have h2 : (Nat.fib (k + 1 + 1) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by exact_mod_cast Nat.fib_add_two
    have h3 : (Nat.fib (m + 1 + 1) : ℤ) = Nat.fib m + Nat.fib (m + 1) := by exact_mod_cast Nat.fib_add_two
    rw [h2, h3]; ring

/-- `F_{w+2s} = L_s F_{w+s} - (-1)^s F_w`. -/
theorem refl_id (w s : ℕ) :
    (Nat.fib (w + s + s) : ℤ) = L s * Nat.fib (w + s) - (-1) ^ s * Nat.fib w := by
  have h1 := fadd (w + s) s
  have h2 := fadd w s
  have h3 := fadd (w + 1) s
  have e : w + s + 1 = w + 1 + s := by ring
  rw [e, h3] at h1
  have h4 : (Nat.fib (w + 1 + 1) : ℤ) = Nat.fib w + Nat.fib (w + 1) := by exact_mod_cast Nat.fib_add_two
  rw [h4] at h1
  rw [h1, h2, ← cas s, L]; ring

/-- `F_{w+2s} - F_w = F_s L_{w+s}` for even `s`. -/
theorem even_id (w s : ℕ) (hs : Even s) :
    (Nat.fib (w + s + s) : ℤ) = Nat.fib w + Nat.fib s * L (w + s) := by
  have h1 := fadd (w + s) s
  have h2 := fadd w s
  have h3 := fadd (w + 1) s
  have e : w + s + 1 = w + 1 + s := by ring
  have h4 : (Nat.fib (w + 1 + 1) : ℤ) = Nat.fib w + Nat.fib (w + 1) := by exact_mod_cast Nat.fib_add_two
  have hc := cas s
  rw [hs.neg_one_pow] at hc
  rw [L, e]
  rw [e] at h1
  rw [h4] at h3
  rw [h1, h3, h2]
  linear_combination (Nat.fib w : ℤ) * hc

theorem fib_mod8 (x : ℕ) : Nat.fib (x + 12) % 8 = Nat.fib x % 8 := by
  have h : Nat.fib (x + 11 + 1) = Nat.fib x * Nat.fib 11 + Nat.fib (x + 1) * Nat.fib 12 := Nat.fib_add x 11
  have h11 : Nat.fib 11 = 89 := by decide
  have h12 : Nat.fib 12 = 144 := by decide
  rw [h11, h12] at h
  have e : x + 12 = x + 11 + 1 := rfl
  rw [e]; omega

theorem fib_mod8' (x : ℕ) : Nat.fib x % 8 = Nat.fib (x % 12) % 8 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.lt_or_ge x 12 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have h1 := ih (x - 12) (by omega)
      have h2 := fib_mod8 (x - 12)
      rw [Nat.sub_add_cancel h] at h2
      rw [h2, h1]
      congr 2
      omega

theorem L_mod8 (y : ℕ) : L y % 8 = (2 * (Nat.fib ((y + 1) % 12) : ℤ) - Nat.fib (y % 12)) % 8 := by
  have h1 := fib_mod8' (y + 1)
  have h2 := fib_mod8' y
  rw [L]; omega

theorem L_table (y : ℕ) :
    ∃ r < 12, y % 12 = r ∧ L y % 8 = (2 * (Nat.fib ((r + 1) % 12) : ℤ) - Nat.fib r) % 8 := by
  refine ⟨y % 12, Nat.mod_lt _ (by norm_num), rfl, ?_⟩
  rw [L_mod8]
  have : (y + 1) % 12 = (y % 12 + 1) % 12 := by omega
  rw [this]

theorem L_ne (y : ℕ) : L y % 8 ≠ 0 := by
  obtain ⟨r, hr, -, h⟩ := L_table y
  rw [h]; interval_cases r <;> decide

theorem L_six (y : ℕ) (h : y % 6 = 0) : L y % 4 = 2 := by
  obtain ⟨r, hr, hy, h8⟩ := L_table y
  have hr' : r = 0 ∨ r = 6 := by omega
  have : L y % 8 = 2 := by rcases hr' with rfl | rfl <;> (rw [h8]; decide)
  omega

theorem odd_three (z : ℕ) (h : z % 6 = 3) : ¬ ((16 : ℤ) ∣ Nat.fib z * L z) := by
  obtain ⟨r, hr, hy, h8⟩ := L_table z
  have hr' : r = 3 ∨ r = 9 := by omega
  have hL : L z % 8 = 4 := by rcases hr' with rfl | rfl <;> (rw [h8]; decide)
  have hF : Nat.fib z % 8 = 2 := by
    rw [fib_mod8', hy]
    rcases hr' with rfl | rfl <;> decide
  obtain ⟨a, ha⟩ : ∃ a : ℤ, L z = 8 * a + 4 := ⟨L z / 8, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (Nat.fib z : ℤ) = 8 * b + 2 := ⟨(Nat.fib z : ℤ) / 8, by omega⟩
  rintro ⟨c, hc⟩
  rw [ha, hb] at hc
  have h2 : (8 * b + 2) * (8 * a + 4) = 16 * (4 * a * b + 2 * b + a) + 8 := by ring
  generalize 4 * a * b + 2 * b + a = t at h2
  omega

theorem two_mul_id (z : ℕ) : (Nat.fib (z + z) : ℤ) = Nat.fib z * L z := by
  rw [fadd z z, L]; ring

theorem pow_dvd_fib (J : ℕ) : ∀ x : ℕ, 2 ^ (J + 3) ∣ Nat.fib x → 6 * 2 ^ J ∣ x := by
  induction J with
  | zero =>
    intro x hx
    have h0 : Nat.fib x % 8 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hx)
    rw [fib_mod8'] at h0
    have hr : x % 12 < 12 := Nat.mod_lt _ (by norm_num)
    have : x % 12 = 0 ∨ x % 12 = 6 := by
      generalize x % 12 = r at h0 hr
      revert h0; interval_cases r <;> decide
    rw [pow_zero, mul_one]; omega
  | succ J ih =>
    intro x hx
    have h1 := ih x ((pow_dvd_pow 2 (by omega)).trans hx)
    obtain ⟨w, hw⟩ := h1
    have hxz : x = 3 * 2 ^ J * w + 3 * 2 ^ J * w := by rw [hw]; ring
    generalize hz : 3 * 2 ^ J * w = z at hxz
    have hz3 : z % 3 = 0 := by rw [← hz, mul_assoc]; exact Nat.mul_mod_right 3 _
    have hdz : ((2 : ℤ) ^ (J + 4)) ∣ Nat.fib z * L z := by
      rw [← two_mul_id, ← hxz]
      have : 2 ^ (J + 1 + 3) ∣ Nat.fib x := hx
      exact_mod_cast this
    have hz6 : z % 6 = 0 := by
      by_contra hne
      have h3 : z % 6 = 3 := by omega
      refine odd_three z h3 (dvd_trans ?_ hdz)
      have : (16 : ℤ) = 2 ^ 4 := by norm_num
      rw [this]; exact pow_dvd_pow 2 (by omega)
    have hL := L_six z hz6
    obtain ⟨c, hc⟩ : ∃ c : ℤ, L z = 2 * (2 * c + 1) := ⟨L z / 4, by omega⟩
    have hdz2 : ((2 : ℤ) ^ (J + 3)) ∣ Nat.fib z * (2 * c + 1) := by
      obtain ⟨d, hd⟩ := hdz
      refine ⟨d, ?_⟩
      rw [hc] at hd
      have : (2 : ℤ) ^ (J + 4) = 2 * 2 ^ (J + 3) := by ring
      rw [this] at hd
      linarith
    have hcop : IsCoprime ((2 : ℤ) ^ (J + 3)) (2 * c + 1) := IsCoprime.pow_left ⟨-c, 1, by ring⟩
    have hF : ((2 : ℤ) ^ (J + 3)) ∣ Nat.fib z := hcop.dvd_of_dvd_mul_right hdz2
    have hF' : 2 ^ (J + 3) ∣ Nat.fib z := by exact_mod_cast hF
    obtain ⟨t, ht⟩ := ih z hF'
    exact ⟨t, by rw [hxz, ht]; ring⟩

/-- A power of two dividing `F_x L_y` forces `x` to be large. -/
theorem key2 {x y J : ℕ} (h : ((2 : ℤ) ^ (J + 5)) ∣ Nat.fib x * L y) : 6 * 2 ^ J ∣ x := by
  apply pow_dvd_fib
  have hL := L_ne y
  have hF : ((2 : ℤ) ^ (J + 3)) ∣ Nat.fib x := by
    rcases Int.even_or_odd' (L y) with ⟨c, hc | hc⟩
    · rcases Int.even_or_odd' c with ⟨d, hd | hd⟩
      · rcases Int.even_or_odd' d with ⟨e, he | he⟩
        · exfalso; omega
        · obtain ⟨q, hq⟩ := h
          have h1 : ((2 : ℤ) ^ (J + 3)) ∣ Nat.fib x * (2 * e + 1) := by
            refine ⟨q, ?_⟩
            rw [hc, hd, he] at hq
            have : (2 : ℤ) ^ (J + 5) = 4 * 2 ^ (J + 3) := by ring
            rw [this] at hq; linarith
          exact (IsCoprime.pow_left (⟨-e, 1, by ring⟩ : IsCoprime (2 : ℤ) (2 * e + 1))).dvd_of_dvd_mul_right h1
      · obtain ⟨q, hq⟩ := h
        have h1 : ((2 : ℤ) ^ (J + 3)) ∣ Nat.fib x * (2 * d + 1) := by
          refine ⟨2 * q, ?_⟩
          rw [hc, hd] at hq
          have : (2 : ℤ) ^ (J + 5) = 4 * 2 ^ (J + 3) := by ring
          rw [this] at hq; linarith
        exact (IsCoprime.pow_left (⟨-d, 1, by ring⟩ : IsCoprime (2 : ℤ) (2 * d + 1))).dvd_of_dvd_mul_right h1
    · rw [hc] at h
      have h1 := (IsCoprime.pow_left (⟨-c, 1, by ring⟩ : IsCoprime (2 : ℤ) (2 * c + 1))).dvd_of_dvd_mul_right h
      exact (pow_dvd_pow 2 (by omega)).trans h1
  exact_mod_cast hF

theorem three_fac {a b c n : ℕ} (hab : a < b) (hbc : b < c) (hc : c ≤ n) (ha : 0 < a) :
    a * b * c ∣ n.factorial := by
  have h1 : a ∣ (b - 1).factorial := Nat.dvd_factorial ha (by omega)
  have h2 : b * (b - 1).factorial = b.factorial := Nat.mul_factorial_pred (by omega)
  have h3 : c * (c - 1).factorial = c.factorial := Nat.mul_factorial_pred (by omega)
  have h4 : b.factorial ∣ (c - 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have h5 : a * b ∣ b.factorial := by
    rw [← h2, mul_comm a b]; exact mul_dvd_mul_left b h1
  have h6 : a * b * c ∣ c.factorial := by
    rw [← h3, mul_comm c]; exact mul_dvd_mul (h5.trans h4) dvd_rfl
  exact h6.trans (Nat.factorial_dvd_factorial hc)

/-- `L_{2i+2}` as a natural number. -/
def g (i : ℕ) : ℕ := 2 * Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2)

theorem g_succ (i : ℕ) : g (i + 1) ≤ 3 * g i ∧ g i < g (i + 1) := by
  have h1 : Nat.fib (2 * (i + 1) + 1) = Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := by
    have : 2 * (i + 1) + 1 = 2 * i + 1 + 2 := by ring
    rw [this, Nat.fib_add_two]
  have h2 : Nat.fib (2 * (i + 1) + 2) = Nat.fib (2 * i + 2) + Nat.fib (2 * (i + 1) + 1) := by
    have : 2 * (i + 1) + 2 = 2 * i + 2 + 2 := by ring
    rw [this, Nat.fib_add_two]; rfl
  have h3 : 0 < Nat.fib (2 * i + 1) := Nat.fib_pos.2 (by omega)
  have h4 : Nat.fib (2 * i + 1) ≤ Nat.fib (2 * i + 2) := Nat.fib_le_fib_succ
  have h5 : Nat.fib (2 * i + 2) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) := Nat.fib_add_two
  have h6 : Nat.fib (2 * i) ≤ Nat.fib (2 * i + 1) := Nat.fib_le_fib_succ
  unfold g
  omega

theorem fib_six (i : ℕ) :
    Nat.fib (6 * i + 6) = Nat.fib (2 * i + 2) * (g i - 1) * (g i + 1) := by
  have hc := cas (2 * i + 1)
  have hodd : Odd (2 * i + 1) := ⟨i, rfl⟩
  rw [hodd.neg_one_pow] at hc
  have hg : 1 ≤ g i := by
    have : 0 < Nat.fib (2 * i + 1) := Nat.fib_pos.2 (by omega)
    unfold g; omega
  have h0 := fadd (2 * i + 2 + (2 * i + 2)) (2 * i + 2)
  have h1 := fadd (2 * i + 2) (2 * i + 2)
  have h2 := fadd (2 * i + 2 + 1) (2 * i + 2)
  have e1 : 2 * i + 2 + (2 * i + 2) + 1 = 2 * i + 2 + 1 + (2 * i + 2) := by ring
  rw [e1, h1, h2] at h0
  have h3 : (Nat.fib (2 * i + 2 + 1) : ℤ) = Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := by
    exact_mod_cast (Nat.fib_add_two (n := 2 * i + 1))
  have h4 : (Nat.fib (2 * i + 2 + 1 + 1) : ℤ) = Nat.fib (2 * i + 2) + Nat.fib (2 * i + 2 + 1) := by
    exact_mod_cast (Nat.fib_add_two (n := 2 * i + 2))
  rw [h4, h3] at h0
  have e3 : 2 * i + 1 + 1 = 2 * i + 2 := rfl
  rw [e3] at hc
  have e6 : 2 * i + 2 + (2 * i + 2) + (2 * i + 2) = 6 * i + 6 := by ring
  rw [e6] at h0
  have hgz : (g i : ℤ) = 2 * Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := by
    unfold g; push_cast; ring
  zify [hg]
  rw [h0, hgz]
  generalize (Nat.fib (2 * i + 1) : ℤ) = x at *
  generalize (Nat.fib (2 * i + 2) : ℤ) = y at *
  linear_combination y * hc

/-- Reduction modulo `F_k` for even `k`: a value `T` with `0 < T`, `3 T < F_k` congruent to `F_m` is itself a
Fibonacci number with index of the same parity as `m`. -/
theorem reduce {k : ℕ} (hk : Even k) (hk3 : 3 ≤ k) {T : ℕ} (hT : 0 < T) (hTk : 3 * T < Nat.fib k) :
    ∀ m : ℕ, ((Nat.fib k : ℤ) ∣ Nat.fib m - T) → ∃ i < k, T = Nat.fib i ∧ (i + m) % 2 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h
    have hFpos : 0 < Nat.fib k := Nat.fib_pos.2 (by omega)
    rcases Nat.lt_or_ge m k with h1 | h1
    · have hlt : Nat.fib m < Nat.fib k := by
        have h2 : Nat.fib m ≤ Nat.fib (k - 1) := Nat.fib_mono (by omega)
        have h3 : Nat.fib (k - 1) < Nat.fib (k - 1 + 1) := Nat.fib_lt_fib_succ (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h3
        omega
      refine ⟨m, h1, ?_, by omega⟩
      obtain ⟨c, hc⟩ := h
      have hc0 : c = 0 := by
        rcases lt_trichotomy c 0 with h2 | h2 | h2
        · exfalso
          have : (Nat.fib k : ℤ) * c ≤ (Nat.fib k : ℤ) * (-1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); omega
          omega
        · exact h2
        · exfalso
          have : (Nat.fib k : ℤ) * 1 ≤ (Nat.fib k : ℤ) * c := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); omega
          omega
      rw [hc0, mul_zero] at hc
      omega
    · rcases Nat.lt_or_ge m (2 * k) with h2 | h2
      · -- m = k + s
        obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h1
        have hsk : s < k := by omega
        obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hsk.le
        have hid := refl_id w s
        have e1 : w + s + s = m := by omega
        have e2 : w + s = k := by omega
        rw [e1, e2] at hid
        rcases Nat.even_or_odd s with hse | hso
        · exfalso
          rw [hse.neg_one_pow] at hid
          obtain ⟨c, hc⟩ := h
          have hd : (Nat.fib k : ℤ) * (L s - c) = Nat.fib w + T := by
            rw [mul_sub, ← hc, hid]; ring
          have hwle : Nat.fib w ≤ Nat.fib k := Nat.fib_mono (by omega)
          rcases Nat.eq_zero_or_pos s with hs0 | hs0
          · have hwk : w = k := by omega
            rw [hwk] at hd
            generalize L s - c = q at hd
            have : q = 1 ∨ q ≤ 0 ∨ 2 ≤ q := by omega
            rcases this with rfl | hq | hq
            · omega
            · have : (Nat.fib k : ℤ) * q ≤ (Nat.fib k : ℤ) * 0 := by
                apply mul_le_mul_of_nonneg_left hq (by positivity)
              omega
            · have : (Nat.fib k : ℤ) * 2 ≤ (Nat.fib k : ℤ) * q := by
                apply mul_le_mul_of_nonneg_left hq (by positivity)
              omega
          · have hs2 : 2 ≤ s := by
              rcases hse with ⟨r, hr⟩; omega
            have hw2 : Nat.fib w ≤ Nat.fib (k - 2) := Nat.fib_mono (by omega)
            have hf : Nat.fib (k - 2 + 2) = Nat.fib (k - 2) + Nat.fib (k - 2 + 1) := Nat.fib_add_two
            have hk2 : k - 2 + 2 = k := by omega
            rw [hk2] at hf
            have hm : Nat.fib (k - 2) ≤ Nat.fib (k - 2 + 1) := Nat.fib_le_fib_succ
            generalize L s - c = q at hd
            have : q ≤ 0 ∨ 1 ≤ q := by omega
            rcases this with hq | hq
            · have : (Nat.fib k : ℤ) * q ≤ (Nat.fib k : ℤ) * 0 := by
                apply mul_le_mul_of_nonneg_left hq (by positivity)
              omega
            · have : (Nat.fib k : ℤ) * 1 ≤ (Nat.fib k : ℤ) * q := by
                apply mul_le_mul_of_nonneg_left hq (by positivity)
              omega
        · rw [hso.neg_one_pow] at hid
          have hwk : w < k := by rcases hso with ⟨r, hr⟩; omega
          have hd : (Nat.fib k : ℤ) ∣ Nat.fib w - T := by
            obtain ⟨c, hc⟩ := h
            exact ⟨c - L s, by rw [mul_sub, ← hc, hid]; ring⟩
          have hwm : w < m := by omega
          obtain ⟨i, hi, hTi, hpar⟩ := ih w hwm hd
          refine ⟨i, hi, hTi, ?_⟩
          rcases hk with ⟨r, hr⟩
          rcases hso with ⟨r', hr'⟩
          omega
      · -- m = w + 2 k
        obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h2
        have hid := even_id w k hk
        have e1 : w + k + k = m := by omega
        rw [e1] at hid
        have hd : (Nat.fib k : ℤ) ∣ Nat.fib w - T := by
          obtain ⟨c, hc⟩ := h
          exact ⟨c - L (w + k), by rw [mul_sub, ← hc, hid]; ring⟩
        obtain ⟨i, hi, hTi, hpar⟩ := ih w (by omega) hd
        exact ⟨i, hi, hTi, by omega⟩

theorem pow_dvd_fac (h : ℕ) : 2 ^ h ∣ (2 * h).factorial := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e : 2 * (h + 1) = 2 * h + 1 + 1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ, pow_succ, mul_comm (2 ^ h)]
    apply mul_dvd_mul
    · exact ⟨h + 1, by ring⟩
    · exact ih.mul_left _

theorem two_pow_le_fib (a : ℕ) : 2 ^ a ≤ Nat.fib (2 * a + 2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : 2 * (a + 1) + 2 = 2 * a + 2 + 2 := by ring
    rw [e, Nat.fib_add_two, pow_succ]
    have : Nat.fib (2 * a + 2) ≤ Nat.fib (2 * a + 2 + 1) := Nat.fib_le_fib_succ
    omega

theorem sq_lt_two_pow (j : ℕ) (hj : 30 ≤ j) : (2 * j + 20) ^ 2 + 10 < 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h1 : (2 * (j + 1) + 20) ^ 2 = (2 * j + 20) ^ 2 + 4 * (2 * j + 20) + 4 := by ring
    have h2 : 80 * (2 * j + 20) ≤ (2 * j + 20) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ 2 j, h1]
    generalize (2 * j + 20) ^ 2 = u at *
    omega

/-- There is no solution with `n` large. -/
theorem no_large (n m : ℕ) (hn : 140000000 ≤ n) (h : Nat.fib m = n.factorial + n * (n + 1) / 2) : False := by
  -- the modulus
  have hex : ∃ i, n < g i + 1 := by
    have hmono : ∀ i, i ≤ g i := by
      intro i
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => have := (g_succ i).2; omega
    exact ⟨n, by have := hmono n; omega⟩
  obtain ⟨i, hi⟩ : ∃ i, g i + 1 ≤ n ∧ n ≤ 3 * g i := by
    classical
    have h0 := Nat.find_spec hex
    rcases hf : Nat.find hex with _ | j
    · rw [hf] at h0
      have : g 0 = 3 := by unfold g; decide
      omega
    · refine ⟨j, ?_, ?_⟩
      · have := Nat.find_min hex (m := j) (by omega)
        omega
      · rw [hf] at h0
        have := (g_succ j).1
        omega
  obtain ⟨hi1, hi2⟩ := hi
  have hx : 0 < Nat.fib (2 * i + 1) := Nat.fib_pos.2 (by omega)
  have hy : 0 < Nat.fib (2 * i + 2) := Nat.fib_pos.2 (by omega)
  have hxy : Nat.fib (2 * i + 1) ≤ Nat.fib (2 * i + 2) := Nat.fib_le_fib_succ
  have hgdef : g i = 2 * Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := rfl
  have hkdvd : Nat.fib (6 * i + 6) ∣ n.factorial := by
    rw [fib_six]
    exact three_fac (by omega) (by omega) hi1 hy
  -- T
  obtain ⟨T, hT⟩ : ∃ T, n * (n + 1) / 2 = T := ⟨_, rfl⟩
  have hT2 : 2 * T ≤ n * (n + 1) := by omega
  have hTpos : 0 < T := by
    rw [← hT]
    have : 2 * 1 ≤ n * (n + 1) := by nlinarith
    omega
  rw [hT] at h
  have hTk : 3 * T < Nat.fib (6 * i + 6) := by
    rw [fib_six]
    have h3 : g i ≤ 3 * Nat.fib (2 * i + 2) := by omega
    have hg1 : 40000000 ≤ g i := by omega
    obtain ⟨q, hq⟩ : ∃ q, g i = q + 1 := ⟨g i - 1, by omega⟩
    rw [hq] at h3 hi2 hg1 ⊢
    rw [Nat.add_sub_cancel]
    have h4 : n * (n + 1) ≤ (3 * (q + 1)) * (3 * (q + 1) + 1) := Nat.mul_le_mul hi2 (by omega)
    have h5 : (q + 1) * q * (q + 1 + 1) ≤ 3 * (Nat.fib (2 * i + 2) * q * (q + 1 + 1)) := by
      calc (q + 1) * q * (q + 1 + 1) ≤ (3 * Nat.fib (2 * i + 2)) * q * (q + 1 + 1) := by gcongr
        _ = _ := by ring
    have h6 : 9 * ((3 * (q + 1)) * (3 * (q + 1) + 1)) < 2 * ((q + 1) * q * (q + 1 + 1)) := by
      have : 39999999 ≤ q := by omega
      nlinarith [mul_nonneg (Nat.zero_le q) (Nat.zero_le q), Nat.mul_le_mul this (Nat.mul_le_mul (le_refl q) (le_refl q))]
    omega
  have hdvd : ((Nat.fib (6 * i + 6) : ℕ) : ℤ) ∣ Nat.fib m - T := by
    rw [h]; push_cast
    have : ((Nat.fib (6 * i + 6) : ℕ) : ℤ) ∣ (n.factorial : ℤ) := by exact_mod_cast hkdvd
    simpa using this
  obtain ⟨r, -, hTr, hpar⟩ := reduce ⟨3 * i + 3, by ring⟩ (by omega) hTpos hTk m hdvd
  -- now `F_m - F_r = n!`
  have hfac : 0 < n.factorial := Nat.factorial_pos n
  have hrm : r < m := by
    by_contra hge
    have : Nat.fib m ≤ Nat.fib r := Nat.fib_mono (by omega)
    omega
  obtain ⟨d, hd⟩ : ∃ d, m = r + d + d := ⟨(m - r) / 2, by omega⟩
  have hdpos : 0 < d := by omega
  obtain ⟨J, hJ⟩ : ∃ J, n / 2 = J + 5 := ⟨n / 2 - 5, by omega⟩
  have hpow : ((2 : ℤ) ^ (J + 5)) ∣ (n.factorial : ℤ) := by
    have h1 : 2 ^ (J + 5) ∣ n.factorial :=
      (pow_dvd_fac (J + 5)).trans (Nat.factorial_dvd_factorial (by omega))
    exact_mod_cast h1
  have hnf : (n.factorial : ℤ) = Nat.fib m - Nat.fib r := by
    have : Nat.fib m = n.factorial + Nat.fib r := by rw [h, ← hTr]
    rw [this]; push_cast; ring
  have hle : 6 * 2 ^ J ≤ m := by
    rcases Nat.even_or_odd d with he | ho
    · have hid := even_id r d he
      rw [← hd] at hid
      have : ((2 : ℤ) ^ (J + 5)) ∣ Nat.fib d * L (r + d) := by
        rw [hnf, hid] at hpow; simpa using hpow
      exact (Nat.le_of_dvd hdpos (key2 this)).trans (by omega)
    · have hid := refl_id r d
      rw [← hd, ho.neg_one_pow] at hid
      have : ((2 : ℤ) ^ (J + 5)) ∣ Nat.fib (r + d) * L d := by
        rw [hnf, hid] at hpow
        have e : L d * (Nat.fib (r + d) : ℤ) - -1 * (Nat.fib r : ℤ) - Nat.fib r = Nat.fib (r + d) * L d := by ring
        rwa [e] at hpow
      exact (Nat.le_of_dvd (by omega) (key2 this)).trans (by omega)
  -- size
  have hup : Nat.fib m < 2 ^ (n * n + 1) := by
    have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    have h2 : n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    have h3 : T < 2 ^ (n * n) := by
      have h4 : T ≤ n * n := by nlinarith
      exact lt_of_le_of_lt h4 Nat.lt_two_pow_self
    rw [← pow_mul] at h2
    rw [h, pow_succ]; omega
  have hlow : 2 ^ (2 ^ J) ≤ Nat.fib m :=
    (two_pow_le_fib (2 ^ J)).trans (Nat.fib_mono (by
      have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      omega))
  have hexp : 2 ^ J < n * n + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt hlow hup)
  have hsq := sq_lt_two_pow J (by omega)
  have hnJ : n ≤ 2 * J + 20 := by omega
  have : n * n ≤ (2 * J + 20) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnJ hnJ
  omega

end OMA.FacTri

theorem OMA.solution : OMA.R_oeis_a101292_R1.H1 := by
  intro n m _ h
  by_contra hlt
  exact OMA.FacTri.no_large n m (by omega) h
