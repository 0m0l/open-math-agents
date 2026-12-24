import OMAStatements.S_oeis_a372457
import Mathlib

/-!
# Reduction of oeis-a372457 to 4 ≤ n ≤ 10 and 11 ≤ n

Reduces `OMA.S_oeis_a372457.main` by:
1. Proving `¬ 9 ∣ k^2 + k + 1` for all `k : ℕ`.
2. Proving that any prime `p ≠ 3` dividing `k^2 + k + 1` satisfies `p % 3 = 1`
   (via `orderOf (k : (ZMod p)ˣ) = 3` and Lagrange's theorem).
3. Proving the base cases `n = 2` and `n = 3` unconditionally (`k = 18`, since `18^2 + 18 + 1 = 7^3`
   and no prime `p ≤ 17` has `p^2 ∣ k^2 + k + 1` for `k < 18`).
4. Splitting `4 ≤ n` into:
   - `H1`: `4 ≤ n ∧ n ≤ 10`.
   - `H2`: `11 ≤ n`.
-/

namespace OMA.R_oeis_a372457_R1

open OMA.S_oeis_a372457

lemma not_nine_dvd_sq_add_add_one (k : ℕ) : ¬ 9 ∣ k ^ 2 + k + 1 := by
  intro h
  have hm : (k ^ 2 + k + 1) % 9 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have hmod : ((k % 9) ^ 2 + k % 9 + 1) % 9 = 0 := by
    simpa [Nat.add_mod, Nat.pow_mod] using hm
  have hlt : k % 9 < 9 := Nat.mod_lt k (by omega)
  generalize k % 9 = r at hmod hlt
  interval_cases r <;> omega

lemma prime_dvd_sq_add_add_one_mod_three {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hdvd : p ∣ k ^ 2 + k + 1) : p % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by
    rintro rfl
    have := Nat.dvd_iff_mod_eq_zero.mp hdvd
    have hmod : ((k % 2) ^ 2 + k % 2 + 1) % 2 = 0 := by
      simpa [Nat.add_mod, Nat.pow_mod] using this
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0] at hmod
    · simp [h1] at hmod
  have hz : ((k : ZMod p) ^ 2 + (k : ZMod p) + 1) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (k ^ 2 + k + 1) p).mpr hdvd
    simpa using this
  have hcube : (k : ZMod p) ^ 3 = 1 := by
    have hmul : ((k : ZMod p) - 1) * ((k : ZMod p) ^ 2 + (k : ZMod p) + 1) = (k : ZMod p) ^ 3 - 1 := by
      ring
    rw [hz, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hne1 : (k : ZMod p) ≠ 1 := by
    intro hk1
    rw [hk1] at hz
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      norm_num at hz ⊢
      exact hz
    have hp_dvd_3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hp_dvd_3 |>.resolve_left hp.ne_one)
  have hk_ne0 : (k : ZMod p) ≠ 0 := by
    intro hk0
    rw [hk0] at hz
    norm_num at hz
  let u : (ZMod p)ˣ := Units.mk0 (k : ZMod p) hk_ne0
  have hu3 : u ^ 3 = 1 := by
    ext; simpa [u] using hcube
  have hu1 : u ≠ 1 := by
    intro h
    apply hne1
    simpa [u] using congrArg Units.val h
  have hord : orderOf u = 3 :=
    orderOf_eq_prime hu3 hu1
  have hdvd_card : 3 ∣ p - 1 := by
    rw [← hord, ← ZMod.card_units p]
    exact orderOf_dvd_card
  have hp_ge : 3 < p := by
    have := hp.two_le
    omega
  omega

private lemma no_small_prime_sq_dvd :
    ∀ k < 18, ∀ p ≤ 17, p.Prime → ¬ p ^ 2 ∣ k ^ 2 + k + 1 := by
  decide

private lemma base_n2_n3 (n k : ℕ) (hn : n = 2 ∨ n = 3)
    (hk : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ n ∣ k ^ 2 + k + 1} k) :
    7 ^ n ∣ k ^ 2 + k + 1 := by
  have h18_mem : 18 ∈ {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ n ∣ k ^ 2 + k + 1} := by
    refine ⟨7, by decide, ?_⟩
    rcases hn with rfl | rfl <;> norm_num
  have hle : k ≤ 18 := hk.2 h18_mem
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rcases hn with rfl | rfl <;> norm_num
  · exfalso
    obtain ⟨p, hp, hdvd⟩ := hk.1
    have hp2_dvd_pn : p ^ 2 ∣ p ^ n := Nat.pow_dvd_pow p (by rcases hn with rfl | rfl <;> omega)
    have hp2_dvd : p ^ 2 ∣ k ^ 2 + k + 1 := dvd_trans hp2_dvd_pn hdvd
    have hpos : 0 < k ^ 2 + k + 1 := by omega
    have hp2_le : p ^ 2 ≤ k ^ 2 + k + 1 := Nat.le_of_dvd hpos hp2_dvd
    have hk2_lt : k ^ 2 + k + 1 ≤ 17 ^ 2 + 17 + 1 := by nlinarith
    have hp_le17 : p ≤ 17 := by nlinarith
    exact no_small_prime_sq_dvd k hlt p hp_le17 hp hp2_dvd

/-- Intermediate exponents `4 ≤ n ≤ 10`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → n ≤ 10 →
    IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ n ∣ k ^ 2 + k + 1} k →
    7 ^ n ∣ k ^ 2 + k + 1

/-- Large exponents `11 ≤ n`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 11 ≤ n →
    IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ n ∣ k ^ 2 + k + 1} k →
    7 ^ n ∣ k ^ 2 + k + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372457.main := by
  intro h1 h2 n k hn hk
  by_cases hn3 : n ≤ 3
  · have : n = 2 ∨ n = 3 := by omega
    exact base_n2_n3 n k this hk
  · by_cases hn10 : n ≤ 10
    · exact h1 n k (by omega) hn10 hk
    · exact h2 n k (by omega) hk

end OMA.R_oeis_a372457_R1
