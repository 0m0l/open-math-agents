import OMAReductions.R_mo_516812_R1_H1_R1_H1_R1

-- Reduction mo-516812.R1.H1.R1.H1.R1.H1.R1 of step mo-516812.R1.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
Length-eight and length-ten near-repunits for odd bases with 5 | b - 1

The step asks, for an odd base `b >= 19` with `5 | b - 1` where both length-4
candidates are composite, for a prime `R n b - b^k` with `8 <= n` and `1 <= k <= n-2`.
Since witnesses for odd bases have even length, testing length 8 (six degree-7
polynomials) and length 10 (eight degree-9 polynomials) pushes any remaining
witness to `12 <= n`.

When `7 | b - 1`, all six length-8 candidates are multiples of 7, and when
`3 | b - 1`, all eight length-10 candidates are multiples of 3. Splitting on
`7 | b - 1` and `3 | b - 1` yields four leaves `H1` through `H4`, all asking
for a witness with `12 <= n`. The converse records that all four leaves follow
from the original target.
-/

open Finset
open OMA.S_mo_516812
open OMA.NearRepunit

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1

/-- Odd bases with `5 | b - 1`, `7 | b - 1`, and `3 | b - 1`, where both length-4
candidates are composite; lengths 8 and 10 are automatically divisible by 7 and 3. -/
def H1 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ∃ n k : ℕ, 12 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Odd bases with `5 | b - 1`, `7 | b - 1`, and `¬ 3 | b - 1`, where both length-4
candidates and all eight length-10 candidates are composite. -/
def H2 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → ¬ 3 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^2 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^6 + b^4 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^9 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime →
    ∃ n k : ℕ, 12 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Odd bases with `5 | b - 1`, `¬ 7 | b - 1`, and `3 | b - 1`, where both length-4
candidates and all six length-8 candidates are composite. -/
def H3 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → ¬ 7 ∣ b - 1 → 3 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ¬ (b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1).Prime →
    ¬ (b^7 + b^6 + b^5 + b^4 + b^3 + b + 1).Prime →
    ¬ (b^7 + b^6 + b^5 + b^4 + b^2 + b + 1).Prime →
    ¬ (b^7 + b^6 + b^5 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^7 + b^6 + b^4 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^7 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime →
    ∃ n k : ℕ, 12 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Odd bases with `5 | b - 1`, `¬ 7 | b - 1`, and `¬ 3 | b - 1`, where both length-4,
all six length-8, and all eight length-10 candidates are composite. -/
def H4 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → ¬ 7 ∣ b - 1 → ¬ 3 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ¬ (b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1).Prime →
    ¬ (b^7 + b^6 + b^5 + b^4 + b^3 + b + 1).Prime →
    ¬ (b^7 + b^6 + b^5 + b^4 + b^2 + b + 1).Prime →
    ¬ (b^7 + b^6 + b^5 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^7 + b^6 + b^4 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^7 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^2 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^6 + b^4 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^7 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^9 + b^8 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime →
    ¬ (b^9 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime →
    ∃ n k : ℕ, 12 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

theorem len8a (b : ℕ) : R 8 b - b^1 = b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len8b (b : ℕ) : R 8 b - b^2 = b^7 + b^6 + b^5 + b^4 + b^3 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len8c (b : ℕ) : R 8 b - b^3 = b^7 + b^6 + b^5 + b^4 + b^2 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len8d (b : ℕ) : R 8 b - b^4 = b^7 + b^6 + b^5 + b^3 + b^2 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len8e (b : ℕ) : R 8 b - b^5 = b^7 + b^6 + b^4 + b^3 + b^2 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len8f (b : ℕ) : R 8 b - b^6 = b^7 + b^5 + b^4 + b^3 + b^2 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len10a (b : ℕ) : R 10 b - b^1 = b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len10b (b : ℕ) : R 10 b - b^2 = b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len10c (b : ℕ) : R 10 b - b^3 = b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^2 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len10d (b : ℕ) : R 10 b - b^4 = b^9 + b^8 + b^7 + b^6 + b^5 + b^3 + b^2 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len10e (b : ℕ) : R 10 b - b^5 = b^9 + b^8 + b^7 + b^6 + b^4 + b^3 + b^2 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len10f (b : ℕ) : R 10 b - b^6 = b^9 + b^8 + b^7 + b^5 + b^4 + b^3 + b^2 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len10g (b : ℕ) : R 10 b - b^7 = b^9 + b^8 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem len10h (b : ℕ) : R 10 b - b^8 = b^9 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1 := by
  simp only [R, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]; omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_516812_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 b hb ho h5 ha hc
  by_cases h7 : 7 ∣ b - 1
  · by_cases hd3 : 3 ∣ b - 1
    · obtain ⟨n, k, hn, hk, hkn, hp⟩ := h1 b hb ho h5 h7 hd3 ha hc
      exact ⟨n, k, by omega, hk, hkn, hp⟩
    · by_cases q1 : (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1).Prime
      · exact ⟨10, 1, by norm_num, by norm_num, by norm_num, by rw [len10a]; exact q1⟩
      by_cases q2 : (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b + 1).Prime
      · exact ⟨10, 2, by norm_num, by norm_num, by norm_num, by rw [len10b]; exact q2⟩
      by_cases q3 : (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^2 + b + 1).Prime
      · exact ⟨10, 3, by norm_num, by norm_num, by norm_num, by rw [len10c]; exact q3⟩
      by_cases q4 : (b^9 + b^8 + b^7 + b^6 + b^5 + b^3 + b^2 + b + 1).Prime
      · exact ⟨10, 4, by norm_num, by norm_num, by norm_num, by rw [len10d]; exact q4⟩
      by_cases q5 : (b^9 + b^8 + b^7 + b^6 + b^4 + b^3 + b^2 + b + 1).Prime
      · exact ⟨10, 5, by norm_num, by norm_num, by norm_num, by rw [len10e]; exact q5⟩
      by_cases q6 : (b^9 + b^8 + b^7 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime
      · exact ⟨10, 6, by norm_num, by norm_num, by norm_num, by rw [len10f]; exact q6⟩
      by_cases q7 : (b^9 + b^8 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime
      · exact ⟨10, 7, by norm_num, by norm_num, by norm_num, by rw [len10g]; exact q7⟩
      by_cases q8 : (b^9 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime
      · exact ⟨10, 8, by norm_num, by norm_num, by norm_num, by rw [len10h]; exact q8⟩
      obtain ⟨n, k, hn, hk, hkn, hp⟩ := h2 b hb ho h5 h7 hd3 ha hc q1 q2 q3 q4 q5 q6 q7 q8
      exact ⟨n, k, by omega, hk, hkn, hp⟩
  · by_cases p1 : (b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1).Prime
    · exact ⟨8, 1, by norm_num, by norm_num, by norm_num, by rw [len8a]; exact p1⟩
    by_cases p2 : (b^7 + b^6 + b^5 + b^4 + b^3 + b + 1).Prime
    · exact ⟨8, 2, by norm_num, by norm_num, by norm_num, by rw [len8b]; exact p2⟩
    by_cases p3 : (b^7 + b^6 + b^5 + b^4 + b^2 + b + 1).Prime
    · exact ⟨8, 3, by norm_num, by norm_num, by norm_num, by rw [len8c]; exact p3⟩
    by_cases p4 : (b^7 + b^6 + b^5 + b^3 + b^2 + b + 1).Prime
    · exact ⟨8, 4, by norm_num, by norm_num, by norm_num, by rw [len8d]; exact p4⟩
    by_cases p5 : (b^7 + b^6 + b^4 + b^3 + b^2 + b + 1).Prime
    · exact ⟨8, 5, by norm_num, by norm_num, by norm_num, by rw [len8e]; exact p5⟩
    by_cases p6 : (b^7 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime
    · exact ⟨8, 6, by norm_num, by norm_num, by norm_num, by rw [len8f]; exact p6⟩
    by_cases hd3 : 3 ∣ b - 1
    · obtain ⟨n, k, hn, hk, hkn, hp⟩ := h3 b hb ho h5 h7 hd3 ha hc p1 p2 p3 p4 p5 p6
      exact ⟨n, k, by omega, hk, hkn, hp⟩
    · by_cases q1 : (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1).Prime
      · exact ⟨10, 1, by norm_num, by norm_num, by norm_num, by rw [len10a]; exact q1⟩
      by_cases q2 : (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b + 1).Prime
      · exact ⟨10, 2, by norm_num, by norm_num, by norm_num, by rw [len10b]; exact q2⟩
      by_cases q3 : (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^2 + b + 1).Prime
      · exact ⟨10, 3, by norm_num, by norm_num, by norm_num, by rw [len10c]; exact q3⟩
      by_cases q4 : (b^9 + b^8 + b^7 + b^6 + b^5 + b^3 + b^2 + b + 1).Prime
      · exact ⟨10, 4, by norm_num, by norm_num, by norm_num, by rw [len10d]; exact q4⟩
      by_cases q5 : (b^9 + b^8 + b^7 + b^6 + b^4 + b^3 + b^2 + b + 1).Prime
      · exact ⟨10, 5, by norm_num, by norm_num, by norm_num, by rw [len10e]; exact q5⟩
      by_cases q6 : (b^9 + b^8 + b^7 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime
      · exact ⟨10, 6, by norm_num, by norm_num, by norm_num, by rw [len10f]; exact q6⟩
      by_cases q7 : (b^9 + b^8 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime
      · exact ⟨10, 7, by norm_num, by norm_num, by norm_num, by rw [len10g]; exact q7⟩
      by_cases q8 : (b^9 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime
      · exact ⟨10, 8, by norm_num, by norm_num, by norm_num, by rw [len10h]; exact q8⟩
      obtain ⟨n, k, hn, hk, hkn, hp⟩ := h4 b hb ho h5 h7 hd3 ha hc p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 q7 q8
      exact ⟨n, k, by omega, hk, hkn, hp⟩

private lemma ne_eight_of_seven {b k : ℕ} (hb : 19 ≤ b) (h7 : 7 ∣ b - 1)
    (hk6 : k ≤ 6) (hp : (R 8 b - b^k).Prime) : False :=
  Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 7) h7 (by decide : 7 ∣ 8 - 1)
    (gcd_base_length (by omega) (by omega) hk6 hp)

private lemma ne_ten_of_three {b k : ℕ} (hb : 19 ≤ b) (h3 : 3 ∣ b - 1)
    (hk8 : k ≤ 8) (hp : (R 10 b - b^k).Prime) : False :=
  Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) h3 (by decide : 3 ∣ 10 - 1)
    (gcd_base_length (by omega) (by omega) hk8 hp)

private lemma ne_eight_of_composite {b k : ℕ} (hk : 1 ≤ k) (hk6 : k ≤ 6)
    (p1 : ¬ (b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1).Prime)
    (p2 : ¬ (b^7 + b^6 + b^5 + b^4 + b^3 + b + 1).Prime)
    (p3 : ¬ (b^7 + b^6 + b^5 + b^4 + b^2 + b + 1).Prime)
    (p4 : ¬ (b^7 + b^6 + b^5 + b^3 + b^2 + b + 1).Prime)
    (p5 : ¬ (b^7 + b^6 + b^4 + b^3 + b^2 + b + 1).Prime)
    (p6 : ¬ (b^7 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime)
    (hp : (R 8 b - b^k).Prime) : False := by
  interval_cases k
  · exact p1 (by rw [← len8a]; exact hp)
  · exact p2 (by rw [← len8b]; exact hp)
  · exact p3 (by rw [← len8c]; exact hp)
  · exact p4 (by rw [← len8d]; exact hp)
  · exact p5 (by rw [← len8e]; exact hp)
  · exact p6 (by rw [← len8f]; exact hp)

private lemma ne_ten_of_composite {b k : ℕ} (hk : 1 ≤ k) (hk8 : k ≤ 8)
    (q1 : ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + 1).Prime)
    (q2 : ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b + 1).Prime)
    (q3 : ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^2 + b + 1).Prime)
    (q4 : ¬ (b^9 + b^8 + b^7 + b^6 + b^5 + b^3 + b^2 + b + 1).Prime)
    (q5 : ¬ (b^9 + b^8 + b^7 + b^6 + b^4 + b^3 + b^2 + b + 1).Prime)
    (q6 : ¬ (b^9 + b^8 + b^7 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime)
    (q7 : ¬ (b^9 + b^8 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime)
    (q8 : ¬ (b^9 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1).Prime)
    (hp : (R 10 b - b^k).Prime) : False := by
  interval_cases k
  · exact q1 (by rw [← len10a]; exact hp)
  · exact q2 (by rw [← len10b]; exact hp)
  · exact q3 (by rw [← len10c]; exact hp)
  · exact q4 (by rw [← len10d]; exact hp)
  · exact q5 (by rw [← len10e]; exact hp)
  · exact q6 (by rw [← len10f]; exact hp)
  · exact q7 (by rw [← len10g]; exact hp)
  · exact q8 (by rw [← len10h]; exact hp)

/-- All four leaves follow from the parent target. -/
theorem converse (h : OMA.R_mo_516812_R1_H1_R1_H1_R1.H1) : H1 ∧ H2 ∧ H3 ∧ H4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb ho h5 h7 h3 ha hc
    obtain ⟨n, k, hn, hk, hkn, hp⟩ := h b hb ho h5 ha hc
    have hev := even_length_of_odd_base (by omega) ho (by omega) hkn hp
    refine ⟨n, k, ?_, hk, hkn, hp⟩
    by_contra! hlt
    rcases (by obtain ⟨m, rfl⟩ := hev; omega : n = 8 ∨ n = 10) with rfl | rfl
    · exact ne_eight_of_seven hb h7 hkn hp
    · exact ne_ten_of_three hb h3 hkn hp
  · intro b hb ho h5 h7 _ ha hc q1 q2 q3 q4 q5 q6 q7 q8
    obtain ⟨n, k, hn, hk, hkn, hp⟩ := h b hb ho h5 ha hc
    have hev := even_length_of_odd_base (by omega) ho (by omega) hkn hp
    refine ⟨n, k, ?_, hk, hkn, hp⟩
    by_contra! hlt
    rcases (by obtain ⟨m, rfl⟩ := hev; omega : n = 8 ∨ n = 10) with rfl | rfl
    · exact ne_eight_of_seven hb h7 hkn hp
    · exact ne_ten_of_composite hk hkn q1 q2 q3 q4 q5 q6 q7 q8 hp
  · intro b hb ho h5 _ h3 ha hc p1 p2 p3 p4 p5 p6
    obtain ⟨n, k, hn, hk, hkn, hp⟩ := h b hb ho h5 ha hc
    have hev := even_length_of_odd_base (by omega) ho (by omega) hkn hp
    refine ⟨n, k, ?_, hk, hkn, hp⟩
    by_contra! hlt
    rcases (by obtain ⟨m, rfl⟩ := hev; omega : n = 8 ∨ n = 10) with rfl | rfl
    · exact ne_eight_of_composite hk hkn p1 p2 p3 p4 p5 p6 hp
    · exact ne_ten_of_three hb h3 hkn hp
  · intro b hb ho h5 _ _ ha hc p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 q7 q8
    obtain ⟨n, k, hn, hk, hkn, hp⟩ := h b hb ho h5 ha hc
    have hev := even_length_of_odd_base (by omega) ho (by omega) hkn hp
    refine ⟨n, k, ?_, hk, hkn, hp⟩
    by_contra! hlt
    rcases (by obtain ⟨m, rfl⟩ := hev; omega : n = 8 ∨ n = 10) with rfl | rfl
    · exact ne_eight_of_composite hk hkn p1 p2 p3 p4 p5 p6 hp
    · exact ne_ten_of_composite hk hkn q1 q2 q3 q4 q5 q6 q7 q8 hp

end OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1
