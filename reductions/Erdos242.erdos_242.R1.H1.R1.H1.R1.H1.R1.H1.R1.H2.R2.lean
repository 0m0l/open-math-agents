import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

-- Reduction Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2 of step Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @KHudali17

/-!
A Type I family for the Erdős–Straus equation, in which `p` divides only one denominator
(Elsholtz and Tao, *Counting the number of solutions to the Erdős–Straus equation on unit
fractions*, §2, https://arxiv.org/pdf/1107.1010).
If `4bcd = mp + 1` and `m ∣ b + c` with `b < c`, put `a = (b + c)/m`; then
`p(b + c) + a = 4abcd` and `4/p = 1/(abd) + 1/(acd) + 1/(bcdp)`.
Below `3·10^6` the witnesses with `m ≤ 199` leave none of the 719 primes of the parent step,
so the case `p < 500000` (H1) is a finite verification.
-/

namespace OMA.Erdos242TypeIFive

/-- The Type I family: a factorisation `4bcd = mp + 1` with `m ∣ b + c` and `b < c`
gives a strict solution. -/
theorem of_typeI {p m b c d : ℕ} (hp : 2 ≤ p) (hbc : b < c) (h : 4 * b * c * d = m * p + 1)
    (hm : m ∣ b + c) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨a, ha⟩ := hm
  have hk : 4 * (b * c * d) = m * p + 1 := by rw [← h]; ring
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; simp at hk
    · exact h0
  have hc : 0 < c := by omega
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp at hk
    · exact h0
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · exact h0
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; omega
    · exact h0
  have hp0 : 0 < p := by omega
  -- the middle denominator is below the largest one: a < b p
  have hbcm : 4 * b * c ≤ m * p + 1 := by
    rw [← h]; exact Nat.le_mul_of_pos_right _ hd
  have hab : a < b * p := by
    by_contra hn
    push Not at hn
    have h1 : 4 * b * (m * (b * p)) ≤ 4 * b * (m * a) := by
      apply Nat.mul_le_mul_left; exact Nat.mul_le_mul_left _ hn
    have h2 : 4 * b * (m * a) = 4 * b * b + 4 * b * c := by rw [← ha]; ring
    have h3 : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hm0 hp0).ne'
    nlinarith [Nat.mul_le_mul_left (4 * b * b) h3]
  refine ⟨a * b * d, a * c * d, b * c * d * p, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos ha0 hb) hd
  · calc a * b * d = (a * d) * b := by ring
      _ < (a * d) * c := Nat.mul_lt_mul_of_pos_left hbc (Nat.mul_pos ha0 hd)
      _ = a * c * d := by ring
  · calc a * c * d = (c * d) * a := by ring
      _ < (c * d) * (b * p) := Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos hc hd)
      _ = b * c * d * p := by ring
  · have h1 : (4 : ℚ) * b * c * d = m * p + 1 := by exact_mod_cast h
    have h2 : (b : ℚ) + c = m * a := by exact_mod_cast ha
    have key : (c : ℚ) * p + b * p + a = 4 * a * b * c * d := by
      linear_combination (p : ℚ) * h2 - (a : ℚ) * h1
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha0.ne'
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have e1 : (4 : ℚ) / p = (c * p + b * p + a) / (a * b * c * d * p) := by
      rw [key]; field_simp
    rw [e1]
    push_cast
    field_simp

end OMA.Erdos242TypeIFive

namespace OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2

open OMA.Erdos242TypeIFive

/-- The residual case with the common factor five, without a Type I witness for `m ≤ 199`,
below `500000`.
A finite statement: every prime below the bound fails one of the hypotheses. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%24 = 1 →
    (p%840 = 1 ∨ p%840 = 121 ∨ p%840 = 169 ∨ p%840 = 289 ∨ p%840 = 361 ∨ p%840 = 529) →
    (p%11 = 1 ∨ p%11 = 2 ∨ p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 6 ∨ p%11 = 9) →
    (p%13 = 1 ∨ p%13 = 2 ∨ p%13 = 3 ∨ p%13 = 4 ∨ p%13 = 5 ∨
      p%13 = 7 ∨ p%13 = 9 ∨ p%13 = 10 ∨ p%13 = 12) →
    (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
    5 ∣ p + 4 → 5 ∣ 4 * p + 1 →
    (∀ m b c d : ℕ, m ≤ 199 → b < c → 4 * b * c * d = m * p + 1 → ¬ m ∣ b + c) →
    p < 500000 →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/x+1/y+1/z

/-- The same case from `500000` on. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%24 = 1 →
    (p%840 = 1 ∨ p%840 = 121 ∨ p%840 = 169 ∨ p%840 = 289 ∨ p%840 = 361 ∨ p%840 = 529) →
    (p%11 = 1 ∨ p%11 = 2 ∨ p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 6 ∨ p%11 = 9) →
    (p%13 = 1 ∨ p%13 = 2 ∨ p%13 = 3 ∨ p%13 = 4 ∨ p%13 = 5 ∨
      p%13 = 7 ∨ p%13 = 9 ∨ p%13 = 10 ∨ p%13 = 12) →
    (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
    5 ∣ p + 4 → 5 ∣ 4 * p + 1 →
    (∀ m b c d : ℕ, m ≤ 199 → b < c → 4 * b * c * d = m * p + 1 → ¬ m ∣ b + c) →
    500000 ≤ p →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/x+1/y+1/z

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hp h24 h840 h11 h13 hP hQ h5a h5b
  rcases Classical.em (∃ m b c d : ℕ, m ≤ 199 ∧ b < c ∧ 4 * b * c * d = m * p + 1 ∧ m ∣ b + c) with hw | hw
  · obtain ⟨m, b, c, d, -, hbc, h, hm⟩ := hw
    exact of_typeI hp.two_le hbc h hm
  · have hn : ∀ m b c d : ℕ, m ≤ 199 → b < c → 4 * b * c * d = m * p + 1 → ¬ m ∣ b + c :=
      fun m b c d e1 e2 e3 e4 => hw ⟨m, b, c, d, e1, e2, e3, e4⟩
    rcases Nat.lt_or_ge p 500000 with hb | hb
    · exact h1 p hp h24 h840 h11 h13 hP hQ h5a h5b hn hb
    · exact h2 p hp h24 h840 h11 h13 hP hQ h5a h5b hn hb

end OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
