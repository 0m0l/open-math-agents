import OMAReductions.R_mse_3286093_R1
import Mathlib

/-!
# Reduction mse-3286093.R1.H1.R1

Establishes the strict power bracket `a ^ (b - 1) < m ^ m < a ^ b < 2 * m ^ m`,
the exact mod-8 parity congruences (`Even m → (a + b) % 8 = 0`,
`Odd m → (a + b) % 8 = (2 * m) % 8`), the 2-adic divisibility `2 ^ (m + 1) ∣ L a b`
when `Even m`, and completely eliminates the adjacent case `m = a + 1` for all odd `a ≥ 3`.
Splits the remaining open core (`a + 2 ≤ m`) into:
- `H1`: the `Odd m` branch (`m + 2 ≤ b`, `(a + b) % 8 = (2 * m) % 8`).
- `H2`: the `Even m` branch (`m + 1 ≤ b`, `(a + b) % 8 = 0`, `2 ^ (m + 1) ∣ L a b`).
-/

namespace OMA.R_mse_3286093_R1_H1_R1

open OMA.S_mse_3286093

private lemma odd_pow_odd_mod_eight {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    x ^ y % 8 = x % 8 := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  have hsq : (2 * u + 1) ^ 2 % 8 = 1 := by
    have : (2 * u + 1) ^ 2 = 4 * u * (u + 1) + 1 := by ring
    rw [this]
    rcases Nat.even_or_odd u with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have : 4 * (w + w) * (w + w + 1) + 1 = 8 * (w * (2 * w + 1)) + 1 := by ring
      rw [this, Nat.mul_add_mod]
    · have : 4 * (2 * w + 1) * (2 * w + 1 + 1) + 1 = 8 * ((2 * w + 1) * (w + 1)) + 1 := by ring
      rw [this, Nat.mul_add_mod]
  rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow]
  simp

private lemma power_bracket {a m : ℕ} (ha : 2 ≤ a) (ham : a < m)
    (hind : ∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) :
    m < Nat.log a (m ^ m) + 1 ∧
      a ^ Nat.log a (m ^ m) < m ^ m ∧
      m ^ m < a ^ (Nat.log a (m ^ m) + 1) := by
  have hm : 0 < m := by omega
  have hpos : 0 < m ^ m := pow_pos hm _
  have hlo : a ^ Nat.log a (m ^ m) ≤ m ^ m :=
    Nat.pow_log_le_self a hpos.ne'
  have hhi : m ^ m < a ^ (Nat.log a (m ^ m) + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < a) (m ^ m)
  refine ⟨?_, lt_of_le_of_ne hlo (hind _ _ (Or.inr (by omega))), hhi⟩
  by_contra h
  have hle : Nat.log a (m ^ m) + 1 ≤ m := by omega
  have hpow : a ^ (Nat.log a (m ^ m) + 1) ≤ a ^ m :=
    Nat.pow_le_pow_right (by omega : 0 < a) hle
  have hlt : a ^ m < m ^ m :=
    Nat.pow_lt_pow_left ham (by omega : m ≠ 0)
  exact (not_lt_of_ge (hpow.trans hlt.le)) hhi

private lemma mod_eight_even {a b m : ℕ} (ha : Odd a) (hb : Odd b) (hm4 : 4 ≤ m)
    (hme : Even m) (heq : a ^ b + b ^ a = 2 * m ^ m) :
    (a + b) % 8 = 0 ∧ 2 ^ (m + 1) ∣ a ^ b + b ^ a := by
  rcases hme with ⟨k, rfl⟩
  have h2m : 2 ^ (k + k + 1) ∣ 2 * (k + k) ^ (k + k) := by
    have hmul : k + k = 2 * k := by omega
    rw [hmul, mul_pow, pow_succ', ← mul_assoc]
    exact dvd_mul_right _ _
  have hdvd : 2 ^ (k + k + 1) ∣ a ^ b + b ^ a := heq ▸ h2m
  have h8 : 8 ∣ a ^ b + b ^ a := by
    have hpow3 : 2 ^ 3 ∣ 2 ^ (k + k + 1) := Nat.pow_dvd_pow 2 (by omega)
    exact dvd_trans (by decide : 8 ∣ 2 ^ 3) (dvd_trans hpow3 hdvd)
  have hmod : (a ^ b + b ^ a) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
  rw [Nat.add_mod, odd_pow_odd_mod_eight ha hb, odd_pow_odd_mod_eight hb ha, ← Nat.add_mod] at hmod
  exact ⟨hmod, hdvd⟩

private lemma mod_eight_odd {a b m : ℕ} (ha : Odd a) (hb : Odd b) (hmo : Odd m)
    (heq : a ^ b + b ^ a = 2 * m ^ m) :
    (a + b) % 8 = (2 * m) % 8 := by
  have h1 : (a ^ b + b ^ a) % 8 = (2 * m ^ m) % 8 := congrArg (· % 8) heq
  rw [Nat.add_mod, odd_pow_odd_mod_eight ha hb, odd_pow_odd_mod_eight hb ha, ← Nat.add_mod] at h1
  rw [Nat.mul_mod, odd_pow_odd_mod_eight hmo hmo, ← Nat.mul_mod] at h1
  exact h1

private lemma adjacent_bound (a : ℕ) (ha7 : 7 ≤ a) :
    2 * (a + 1) ^ (a + 1) < a ^ (a + 2) := by
  have ha_pos : (0 : ℝ) < a := by positivity
  have h1 : ((a + 1 : ℕ) : ℝ) / (a : ℝ) = 1 + 1 / (a : ℝ) := by
    push_cast; field_simp
  have hexp : (1 + 1 / (a : ℝ)) ^ a ≤ Real.exp 1 := by
    calc (1 + 1 / (a : ℝ)) ^ a ≤ (Real.exp (1 / (a : ℝ))) ^ a := by
          gcongr
          linarith [Real.add_one_le_exp (1 / (a : ℝ))]
      _ = Real.exp ((a : ℝ) * (1 / (a : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by congr 1; field_simp
  have he3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hreal : (2 * ((a + 1 : ℕ) : ℝ) ^ (a + 1)) < ((a : ℝ) ^ (a + 2)) := by
    have hpow : ((a + 1 : ℕ) : ℝ) ^ (a + 1) =
        ((a : ℝ) ^ (a + 1)) * (1 + 1 / (a : ℝ)) ^ a * (1 + 1 / (a : ℝ)) := by
      have hdiv : ((a + 1 : ℕ) : ℝ) = (a : ℝ) * (1 + 1 / (a : ℝ)) := by
        rw [← h1]; field_simp
      rw [hdiv, mul_pow, pow_succ]
      ring
    rw [hpow]
    have ha7r : (7 : ℝ) ≤ a := by exact_mod_cast ha7
    have hfrac : (1 + 1 / (a : ℝ)) ≤ 8 / 7 := by
      have : 1 / (a : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) ha7r
      linarith
    have hcoeff : 2 * (1 + 1 / (a : ℝ)) ^ a * (1 + 1 / (a : ℝ)) < (a : ℝ) := by
      have hpos1 : 0 ≤ (1 + 1 / (a : ℝ)) ^ a := by positivity
      have hpos2 : (0 : ℝ) ≤ 1 + 1 / (a : ℝ) := by positivity
      calc 2 * (1 + 1 / (a : ℝ)) ^ a * (1 + 1 / (a : ℝ))
          ≤ 2 * Real.exp 1 * (8 / 7) := by nlinarith
        _ < 2 * 3 * (8 / 7) := by linarith
        _ < 7 := by norm_num
        _ ≤ a := ha7r
    have hapow : (0 : ℝ) < (a : ℝ) ^ (a + 1) := by positivity
    calc
      2 * ((a : ℝ) ^ (a + 1) * (1 + 1 / (a : ℝ)) ^ a * (1 + 1 / (a : ℝ))) =
          (a : ℝ) ^ (a + 1) * (2 * (1 + 1 / (a : ℝ)) ^ a * (1 + 1 / (a : ℝ))) := by ring
      _ < (a : ℝ) ^ (a + 1) * (a : ℝ) := mul_lt_mul_of_pos_left hcoeff hapow
      _ = (a : ℝ) ^ (a + 2) := (pow_succ (a : ℝ) (a + 1)).symm
  exact_mod_cast hreal

private lemma no_adjacent {a : ℕ} (ha : 2 ≤ a) (hao : Odd a)
    (hbo : Odd (Nat.log a ((a + 1) ^ (a + 1)) + 1))
    (hind : ∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ (a + 1) ^ l) :
    L a (Nat.log a ((a + 1) ^ (a + 1)) + 1) ≠ L (a + 1) (a + 1) := by
  intro heq
  set m := a + 1
  set b := Nat.log a (m ^ m) + 1
  have hbr := power_bracket ha (by omega : a < m) hind
  have hab : a ^ b + b ^ a = 2 * m ^ m := by
    simpa [L, two_mul] using heq
  have ha_ge3 : 3 ≤ a := by rcases hao with ⟨u, rfl⟩; omega
  by_cases ha3 : a = 3
  · subst ha3
    have hlog3 : Nat.log 3 (4 ^ 4) = 5 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    have hb6 : Nat.log 3 (4 ^ 4) + 1 = 6 := by omega
    change Odd (Nat.log 3 (4 ^ 4) + 1) at hbo
    rw [hb6] at hbo
    rcases hbo with ⟨k, hk⟩
    omega
  · by_cases ha5 : a = 5
    · subst ha5
      have hlog5 : Nat.log 5 (6 ^ 6) = 6 :=
        Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
      have hb7 : Nat.log 5 (6 ^ 6) + 1 = 7 := by omega
      change 5 ^ (Nat.log 5 (6 ^ 6) + 1) + (Nat.log 5 (6 ^ 6) + 1) ^ 5 = 2 * 6 ^ 6 at hab
      rw [hb7] at hab
      norm_num at hab
    · have ha7 : 7 ≤ a := by rcases hao with ⟨u, rfl⟩; omega
      have hbd : 2 * m ^ m < a ^ (a + 2) := adjacent_bound a ha7
      have hb_ge : a + 2 ≤ b := by omega
      have hpow_le : a ^ (a + 2) ≤ a ^ b := Nat.pow_le_pow_right (by omega) hb_ge
      have hba_pos : 0 < b ^ a := pow_pos (by omega) a
      omega

/-- Open `Odd m` diagonal branch with `a + 2 ≤ m`, strict power bracket, and mod-8 constraint. -/
def H1 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → a + 2 ≤ m → Odd a → Odd m →
    Odd (Nat.log a (m ^ m) + 1) →
    m + 2 ≤ Nat.log a (m ^ m) + 1 →
    a ^ Nat.log a (m ^ m) < m ^ m →
    m ^ m < a ^ (Nat.log a (m ^ m) + 1) →
    a ^ (Nat.log a (m ^ m) + 1) < 2 * m ^ m →
    (a + (Nat.log a (m ^ m) + 1)) % 8 = (2 * m) % 8 →
    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →
    L a (Nat.log a (m ^ m) + 1) ≠ L m m

/-- Open `Even m` diagonal branch with `a + 2 ≤ m`, strict power bracket, mod-8, and 2-adic constraint. -/
def H2 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → a + 2 ≤ m → Odd a → Even m →
    Odd (Nat.log a (m ^ m) + 1) →
    m + 1 ≤ Nat.log a (m ^ m) + 1 →
    a ^ Nat.log a (m ^ m) < m ^ m →
    m ^ m < a ^ (Nat.log a (m ^ m) + 1) →
    a ^ (Nat.log a (m ^ m) + 1) < 2 * m ^ m →
    (a + (Nat.log a (m ^ m) + 1)) % 8 = 0 →
    2 ^ (m + 1) ∣ L a (Nat.log a (m ^ m) + 1) →
    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →
    L a (Nat.log a (m ^ m) + 1) ≠ L m m

theorem main : H1 → H2 → OMA.R_mse_3286093_R1.H1 := by
  intro h1 h2 a m ha ham hao hbo hind heq
  by_cases hadj : m = a + 1
  · subst hadj
    exact no_adjacent ha hao hbo hind heq
  · have hm_ge : a + 2 ≤ m := by omega
    obtain ⟨hmb, hlo, hhi⟩ := power_bracket ha ham hind
    set b := Nat.log a (m ^ m) + 1
    have hab : a ^ b + b ^ a = 2 * m ^ m := by
      simpa [L, two_mul] using heq
    have hba_pos : 0 < b ^ a := pow_pos (by omega) a
    have hab_lt : a ^ b < 2 * m ^ m := by omega
    rcases Nat.even_or_odd m with hme | hmo
    · have hm4 : 4 ≤ m := by rcases hao with ⟨u, rfl⟩; omega
      obtain ⟨hmod8, h2dvd⟩ := mod_eight_even hao hbo hm4 hme hab
      have h2dvdL : 2 ^ (m + 1) ∣ L a b := by simpa [L] using h2dvd
      exact h2 a m ha hm_ge hao hme hbo (by omega) hlo hhi hab_lt hmod8 h2dvdL hind heq
    · have hmb2 : m + 2 ≤ b := by
        rcases hmo with ⟨u, rfl⟩
        rcases hbo with ⟨v, hv⟩
        omega
      have hmod8 := mod_eight_odd hao hbo hmo hab
      exact h1 a m ha hm_ge hao hmo hbo hmb2 hlo hhi hab_lt hmod8 hind heq

end OMA.R_mse_3286093_R1_H1_R1
