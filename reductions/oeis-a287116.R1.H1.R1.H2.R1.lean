import OMAReductions.R_oeis_a287116_R1_H1_R1
import Mathlib

/-!
Next split of step H2 of oeis-a287116.R1.H1.R1 (n % 16 = 4 or 8): a higher parameter bound and a finer residue split.

Rep n asks for n + d = 4 * M with a * b dividing M and d dividing a + b. As in the parent step, two
witness families are proved for every parameter value:
* pattern A (a, k): some divisor q of n + 4*a*a*k has q + 1 divisible by 4*a*k;
* pattern B (a): some divisor q of n + a has q + 1 divisible by 4*a.
The parent step leaves the n with no such witness for parameters up to 20. Here the bound goes up
to 100, which removes every number the parent step leaves below 10^10 (1648836 needs a*k = 21).
The classes n % 16 = 8 and n % 32 = 20 are closed outright: there (n + 4) / 4 or (n + 4) / 8 is 3 mod 4,
a pattern A witness with a = k = 1. What is left, n % 32 = 4, is split by n % 64 (4 or 36). Both classes keep
squares (4 times an odd square), so no finite set of residue classes can close either hypothesis.
Proof written by Claude Code (AI), checked by Lean.
-/
-- Credit: @adammcarter

namespace OMA.R_oeis_a287116_R1_H1_R1_H2_R1

open OMA.S_oeis_a287116

/-- n % 64 = 4 with no divisor-pattern witness for parameters up to 100. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 64 = 4 → ¬ IsSquare n →
    (∀ a q : ℕ, 0 < a → a ≤ 100 → q ∣ n + a → ¬ 4 * a ∣ q + 1) →
    (∀ a k q : ℕ, 0 < a → 0 < k → a * k ≤ 100 → q ∣ n + 4 * a * a * k → ¬ 4 * a * k ∣ q + 1) →
    Rep n

/-- n % 64 = 36 with no divisor-pattern witness for parameters up to 100. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 64 = 36 → ¬ IsSquare n →
    (∀ a q : ℕ, 0 < a → a ≤ 100 → q ∣ n + a → ¬ 4 * a ∣ q + 1) →
    (∀ a k q : ℕ, 0 < a → 0 < k → a * k ≤ 100 → q ∣ n + 4 * a * a * k → ¬ 4 * a * k ∣ q + 1) →
    Rep n

/-- Pattern A: if q divides n + 4*a*a*k and 4*a*k divides q + 1, write n + 4*a*a*k = q * m and
q + 1 = 4*a*k*s; then a + b = s * m defines b, and (a, b, a*k*b, m) is a witness. -/
lemma rep_of_patternA (n a k q : ℕ) (hn : 0 < n) (hq : q ∣ n + 4 * a * a * k)
    (hd : 4 * a * k ∣ q + 1) : Rep n := by
  obtain ⟨m, hm⟩ := hq
  obtain ⟨s, hs⟩ := hd
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hs
    · exact h
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hs
    · exact h
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; omega
    · exact h
  have key : 4 * a * k * (s * m) = n + m + 4 * a * k * a := by
    have : (q + 1) * m = 4 * a * k * s * m := by rw [hs]
    nlinarith [this, hm]
  have hlt : a < s * m := by
    by_contra hc
    have h1 : 4 * a * k * (s * m) ≤ 4 * a * k * a := Nat.mul_le_mul_left _ (Nat.le_of_not_lt hc)
    omega
  obtain ⟨b, hb⟩ : ∃ b, s * m = a + b := ⟨s * m - a, by omega⟩
  have hb0 : 0 < b := by omega
  refine ⟨a, b, a * k * b, m, ha, hb0, by positivity, hm0, ?_, ⟨k, by ring⟩, ⟨s, by rw [← hb]; ring⟩⟩
  rw [hb] at key
  nlinarith [key]

/-- Pattern B: if q divides n + a and 4*a divides q + 1, write n + a = q * m and q + 1 = 4*a*t;
then (a, m, a*m*t, a + m) is a witness. -/
lemma rep_of_patternB (n a q : ℕ) (hq : q ∣ n + a) (hd : 4 * a ∣ q + 1) : Rep n := by
  obtain ⟨m, hm⟩ := hq
  obtain ⟨t, ht⟩ := hd
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ht
    · exact h
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; omega
    · exact h
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨a, m, a * m * t, a + m, ha, hm0, by positivity, by omega, ?_, ⟨t, by ring⟩, dvd_rfl⟩
  have : (q + 1) * m = 4 * a * t * m := by rw [ht]
  nlinarith [this, hm]

theorem main : H1 → H2 → OMA.R_oeis_a287116_R1_H1_R1.H2 := by
  intro h1 h2 n h48 hsq _ _
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd ⟨0, rfl⟩ hsq
    · exact h
  by_cases hB : ∃ a q, 0 < a ∧ a ≤ 100 ∧ q ∣ n + a ∧ 4 * a ∣ q + 1
  · obtain ⟨a, q, -, -, hq, hd⟩ := hB
    exact rep_of_patternB n a q hq hd
  by_cases hA : ∃ a k q, 0 < a ∧ 0 < k ∧ a * k ≤ 100 ∧ q ∣ n + 4 * a * a * k ∧ 4 * a * k ∣ q + 1
  · obtain ⟨a, k, q, -, -, -, hq, hd⟩ := hA
    exact rep_of_patternA n a k q hn hq hd
  have cB : ∀ a q : ℕ, 0 < a → a ≤ 100 → q ∣ n + a → ¬ 4 * a ∣ q + 1 :=
    fun a q p1 p2 p3 p4 => hB ⟨a, q, p1, p2, p3, p4⟩
  have cA : ∀ a k q : ℕ, 0 < a → 0 < k → a * k ≤ 100 → q ∣ n + 4 * a * a * k →
      ¬ 4 * a * k ∣ q + 1 :=
    fun a k q p1 p2 p3 p4 p5 => hA ⟨a, k, q, p1, p2, p3, p4, p5⟩
  rcases (by omega : n % 16 = 8 ∨ n % 32 = 20 ∨ n % 64 = 4 ∨ n % 64 = 36) with h | h | h | h
  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) (cA 1 1 ((n + 4) / 4) one_pos one_pos (by norm_num)
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega))))
  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) (cA 1 1 ((n + 4) / 8) one_pos one_pos (by norm_num)
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega))))
  · exact h1 n h hsq cB cA
  · exact h2 n h hsq cB cA

end OMA.R_oeis_a287116_R1_H1_R1_H2_R1
