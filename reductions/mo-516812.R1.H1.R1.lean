import OMAReductions.R_mo_516812_R1

-- Reduction mo-516812.R1.H1.R1 of step mo-516812.R1.H1
-- Credit: @bigdegenenergy

/-!
Short near-repunits first, then a parity split

The step `OMA.R_mo_516812_R1.H1` asks, for every base `b ≥ 19`, for a prime of
the form `R n b - b^k` with `3 ≤ n` and `1 ≤ k ≤ n-2`. The three shortest
candidates are explicit polynomials:

* `R 3 b - b = b^2 + 1`,
* `R 4 b - b = b^3 + b^2 + 1`,
* `R 4 b - b^2 = b^3 + b + 1`.

If one of them is prime, the step holds at that base. The remaining bases split
by parity. For an odd base `b^2 + 1` is even, and the parent reduction shows
that every witness for an odd base has even length, so a remaining witness has
length at least 6. For an even base a remaining witness has length at least 5.
-/

open Finset
open OMA.S_mo_516812

namespace OMA.R_mo_516812_R1_H1_R1

/-- Odd bases where neither length-4 candidate is prime. -/
def H1 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ∃ n k : ℕ, 6 ≤ n ∧ 1 ≤ k ∧ k ≤ n-2 ∧ (R n b - b^k).Prime

/-- Even bases where none of the three shortest candidates is prime. -/
def H2 : Prop := ∀ b : ℕ, 19 ≤ b → Even b →
    ¬ (b^2 + 1).Prime → ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ∃ n k : ℕ, 5 ≤ n ∧ 1 ≤ k ∧ k ≤ n-2 ∧ (R n b - b^k).Prime

theorem len3 (b : ℕ) : R 3 b - b^1 = b^2 + 1 := by
  simp [R, sum_range_succ]
  omega

theorem len4a (b : ℕ) : R 4 b - b^1 = b^3 + b^2 + 1 := by
  simp [R, sum_range_succ]
  omega

theorem len4b (b : ℕ) : R 4 b - b^2 = b^3 + b + 1 := by
  simp [R, sum_range_succ]
  omega

theorem main : H1 → H2 → OMA.R_mo_516812_R1.H1 := by
  intro h1 h2 b hb
  by_cases ha : (b^3 + b^2 + 1).Prime
  · exact ⟨4, 1, by norm_num, by norm_num, by norm_num, by rw [len4a]; exact ha⟩
  by_cases hc : (b^3 + b + 1).Prime
  · exact ⟨4, 2, by norm_num, by norm_num, by norm_num, by rw [len4b]; exact hc⟩
  rcases Nat.even_or_odd b with he | ho
  · by_cases hq : (b^2 + 1).Prime
    · exact ⟨3, 1, by norm_num, by norm_num, by norm_num, by rw [len3]; exact hq⟩
    obtain ⟨n, k, hn, hk, hkn, hp⟩ := h2 b hb he hq ha hc
    exact ⟨n, k, by omega, hk, hkn, hp⟩
  · obtain ⟨n, k, hn, hk, hkn, hp⟩ := h1 b hb ho ha hc
    exact ⟨n, k, by omega, hk, hkn, hp⟩

end OMA.R_mo_516812_R1_H1_R1
