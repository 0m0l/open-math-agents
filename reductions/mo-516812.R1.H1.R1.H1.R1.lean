import OMAReductions.R_mo_516812_R1_H1_R1

-- Reduction mo-516812.R1.H1.R1.H1.R1 of step mo-516812.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
Length-six near-repunits for odd bases, then a split modulo five

The step asks, for an odd base `b ≥ 19` where both length-4 candidates are
composite, for a prime `R n b - b^k` with `6 ≤ n` and `1 ≤ k ≤ n-2`.
The four length-6 candidates are explicit quintics:

* `R 6 b - b   = b^5 + b^4 + b^3 + b^2 + 1`,
* `R 6 b - b^2 = b^5 + b^4 + b^3 + b + 1`,
* `R 6 b - b^3 = b^5 + b^4 + b^2 + b + 1`,
* `R 6 b - b^4 = b^5 + b^3 + b^2 + b + 1`.

If one of them is prime, the step holds at that base. Otherwise a witness
must have length at least 7, and since witnesses for odd bases have even
length, at least 8. When `5 ∣ b - 1`, all four quintics are multiples of 5,
so length 6 never helps there; H1 covers those bases. H2 covers the other
odd bases, where all four quintics are composite.
-/

open Finset
open OMA.S_mo_516812

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1

/-- Odd bases with `5 ∣ b - 1` where both length-4 candidates are composite. -/
def H1 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ∃ n k : ℕ, 8 ≤ n ∧ 1 ≤ k ∧ k ≤ n-2 ∧ (R n b - b^k).Prime

/-- Odd bases with `¬ 5 ∣ b - 1` where the two length-4 candidates and the
four length-6 candidates are all composite. -/
def H2 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → ¬ 5 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ¬ (b^5 + b^4 + b^3 + b^2 + 1).Prime → ¬ (b^5 + b^4 + b^3 + b + 1).Prime →
    ¬ (b^5 + b^4 + b^2 + b + 1).Prime → ¬ (b^5 + b^3 + b^2 + b + 1).Prime →
    ∃ n k : ℕ, 8 ≤ n ∧ 1 ≤ k ∧ k ≤ n-2 ∧ (R n b - b^k).Prime

theorem len6a (b : ℕ) : R 6 b - b^1 = b^5 + b^4 + b^3 + b^2 + 1 := by
  simp [R, sum_range_succ]
  omega

theorem len6b (b : ℕ) : R 6 b - b^2 = b^5 + b^4 + b^3 + b + 1 := by
  simp [R, sum_range_succ]
  omega

theorem len6c (b : ℕ) : R 6 b - b^3 = b^5 + b^4 + b^2 + b + 1 := by
  simp [R, sum_range_succ]
  omega

theorem len6d (b : ℕ) : R 6 b - b^4 = b^5 + b^3 + b^2 + b + 1 := by
  simp [R, sum_range_succ]
  omega

theorem main : H1 → H2 → OMA.R_mo_516812_R1_H1_R1.H1 := by
  intro h1 h2 b hb ho ha hc
  by_cases h5 : 5 ∣ b - 1
  · obtain ⟨n, k, hn, hk, hkn, hp⟩ := h1 b hb ho h5 ha hc
    exact ⟨n, k, by omega, hk, hkn, hp⟩
  by_cases p1 : (b^5 + b^4 + b^3 + b^2 + 1).Prime
  · exact ⟨6, 1, by norm_num, by norm_num, by norm_num, by rw [len6a]; exact p1⟩
  by_cases p2 : (b^5 + b^4 + b^3 + b + 1).Prime
  · exact ⟨6, 2, by norm_num, by norm_num, by norm_num, by rw [len6b]; exact p2⟩
  by_cases p3 : (b^5 + b^4 + b^2 + b + 1).Prime
  · exact ⟨6, 3, by norm_num, by norm_num, by norm_num, by rw [len6c]; exact p3⟩
  by_cases p4 : (b^5 + b^3 + b^2 + b + 1).Prime
  · exact ⟨6, 4, by norm_num, by norm_num, by norm_num, by rw [len6d]; exact p4⟩
  obtain ⟨n, k, hn, hk, hkn, hp⟩ := h2 b hb ho h5 ha hc p1 p2 p3 p4
  exact ⟨n, k, by omega, hk, hkn, hp⟩

end OMA.R_mo_516812_R1_H1_R1_H1_R1
