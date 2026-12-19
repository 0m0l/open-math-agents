import OMAStatements.S_oeis_a287116
import Mathlib

/-!
Reduction R1 of oeis-a287116: a residue-class split.

A nonsquare positive integer is shown to be of the form 4M - d (with a*b | M and d | a + b) by
explicit witnesses whenever
* n % 4 = 3, or n % 8 = 5, or n % 16 = 12;
* n + 1 has a divisor q with q % 4 = 3 (this covers n % 4 = 2 and n % 3 = 2);
* n + 4 has a divisor q with q % 4 = 3.
What is left is two hard classes (H1: multiples of 4, H2: n % 8 = 1, both with n + 1 and n + 4
free of divisors that are 3 mod 4, about one integer in twenty below 20000), plus the finite
check that 288, 336 and 4545 are not representable (H3).
-/
-- Credit: @adammcarter

namespace OMA.R_oeis_a287116_R1

open OMA.S_oeis_a287116

/-- Hard class 1: nonsquare multiples of 4 outside the classes covered by explicit witnesses. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 4 = 0 → n % 16 ≠ 12 → ¬ IsSquare n → n ≠ 288 → n ≠ 336 →
    (∀ q : ℕ, q ∣ n + 1 → q % 4 ≠ 3) → (∀ q : ℕ, q ∣ n + 4 → q % 4 ≠ 3) → Rep n

/-- Hard class 2: nonsquare n with n % 8 = 1 outside the classes covered by explicit witnesses. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 1 → ¬ IsSquare n → n ≠ 4545 →
    (∀ q : ℕ, q ∣ n + 1 → q % 4 ≠ 3) → (∀ q : ℕ, q ∣ n + 4 → q % 4 ≠ 3) → Rep n

/-- The finite part: the three listed terms are not representable. -/
def H3 : Prop := ¬ Rep 288 ∧ ¬ Rep 336 ∧ ¬ Rep 4545

/-- If n + 1 has a divisor q with q % 4 = 3, take a = 1, b = (n + 1) / q, d = b + 1. -/
lemma rep_of_dvd_add_one (n q : ℕ) (hq : q ∣ n + 1) (h3 : q % 4 = 3) : Rep n := by
  obtain ⟨m, hm⟩ := hq
  obtain ⟨t, rfl⟩ : ∃ t, q = 4 * t + 3 := ⟨q / 4, by omega⟩
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  refine ⟨1, m, m * (t + 1), m + 1, one_pos, hm0, by positivity, by omega, ?_, ?_, ?_⟩
  · nlinarith
  · simp
  · rw [add_comm]

/-- If n + 4 has a divisor q with q % 4 = 3, take a = 1, b = M, d = (n + 4) / q. -/
lemma rep_of_dvd_add_four (n q : ℕ) (hn : 0 < n) (hq : q ∣ n + 4) (h3 : q % 4 = 3) : Rep n := by
  obtain ⟨m, hm⟩ := hq
  obtain ⟨t, rfl⟩ : ∃ t, q = 4 * t + 3 := ⟨q / 4, by omega⟩
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have h2 : 2 ≤ m * (t + 1) := by nlinarith
  refine ⟨1, m * (t + 1) - 1, m * (t + 1) - 1, m, one_pos, by omega, by omega, hm0, ?_, ?_, ?_⟩
  · have : n + 4 + m = 4 * (m * (t + 1)) := by nlinarith
    omega
  · simp
  · refine ⟨t + 1, ?_⟩
    omega

lemma rep_of_mod_four (n : ℕ) (h : n % 4 = 3) : Rep n :=
  ⟨1, 1, (n + 1) / 4, 1, one_pos, one_pos, by omega, one_pos, by omega, by simp, by simp⟩

lemma rep_of_mod_eight (n : ℕ) (h : n % 8 = 5) : Rep n :=
  ⟨1, 2, (n + 3) / 4, 3, one_pos, two_pos, by omega, by norm_num, by omega,
    ⟨(n + 3) / 8, by omega⟩, by norm_num⟩

lemma rep_of_mod_sixteen (n : ℕ) (h : n % 16 = 12) : Rep n :=
  ⟨2, 2, (n + 4) / 4, 4, two_pos, two_pos, by omega, by norm_num, by omega,
    ⟨(n + 4) / 16, by omega⟩, by norm_num⟩

lemma not_isSquare_of_lt {n r : ℕ} (h1 : r * r < n) (h2 : n < (r + 1) * (r + 1)) :
    ¬ IsSquare n := by
  rintro ⟨s, rfl⟩
  have : r < s := by nlinarith
  have : s < r + 1 := by nlinarith
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a287116.main := by
  intro h1 h2 h3
  obtain ⟨h288, h336, h4545⟩ := h3
  ext n
  simp only [Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, hsq, hrep⟩
    by_contra hne
    push_neg at hne
    obtain ⟨n288, n336, n4545⟩ := hne
    apply hrep
    by_cases ha : ∃ q, q ∣ n + 1 ∧ q % 4 = 3
    · obtain ⟨q, hq, hq3⟩ := ha
      exact rep_of_dvd_add_one n q hq hq3
    by_cases hb : ∃ q, q ∣ n + 4 ∧ q % 4 = 3
    · obtain ⟨q, hq, hq3⟩ := hb
      exact rep_of_dvd_add_four n q hpos hq hq3
    push_neg at ha hb
    have ha' : ∀ q : ℕ, q ∣ n + 1 → q % 4 ≠ 3 := ha
    have hb' : ∀ q : ℕ, q ∣ n + 4 → q % 4 ≠ 3 := hb
    have h4 : n % 4 ≠ 2 := fun h => ha (n + 1) dvd_rfl (by omega)
    rcases (by omega : n % 4 = 3 ∨ n % 8 = 5 ∨ n % 16 = 12 ∨ (n % 4 = 0 ∧ n % 16 ≠ 12) ∨
        n % 8 = 1 ∨ n % 4 = 2) with h | h | h | ⟨h, h'⟩ | h | h
    · exact rep_of_mod_four n h
    · exact rep_of_mod_eight n h
    · exact rep_of_mod_sixteen n h
    · exact h1 n h h' hsq n288 n336 ha' hb'
    · exact h2 n h hsq n4545 ha' hb'
    · exact absurd h h4
  · rintro (rfl | rfl | rfl)
    · exact ⟨by norm_num, not_isSquare_of_lt (r := 16) (by norm_num) (by norm_num), h288⟩
    · exact ⟨by norm_num, not_isSquare_of_lt (r := 18) (by norm_num) (by norm_num), h336⟩
    · exact ⟨by norm_num, not_isSquare_of_lt (r := 67) (by norm_num) (by norm_num), h4545⟩

end OMA.R_oeis_a287116_R1
