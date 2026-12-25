import OMAReductions.R_oeis_a336744_R2
import Mathlib

/-!
# A336744 — explicit periodic points in six families of bases

Credit to @MBimrose for reduction R2 (PR #292789) and its two-digit lemma,
and to @pankajarm for this reduction. The parent asks for a nontrivial
periodic point for every base at least six congruent to 2 modulo 4 with
b² + 1 prime. The first three steps below dispense with the primality
hypothesis altogether on four progressions and two quadratic families.

For two pairs of digits (x,y) and (u,v), the identities x²+y² = ub+v
and u²+v² = xb+y suffice. H4 only calls for the remaining bases. No
upper bound on the period of a witness is imposed in that step.
-/

namespace OMA.R_oeis_a336744_R2_H1_R1
open OMA.S_oeis_a336744

theorem cycle_of_digits (b x y u v : ℕ) (hb : 2 ≤ b)
    (hx : x < b) (hy : y < b) (hu : u < b) (hv : v < b)
    (hpos : 1 ≤ x) (h : x ^ 2 + y ^ 2 = u * b + v)
    (k : u ^ 2 + v ^ 2 = x * b + y) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  have hlarge : 2 ≤ x * b + y := by
    have := Nat.mul_le_mul_right b hpos
    omega
  refine ⟨x * b + y, by omega, by omega, 2, by decide, ?_⟩
  change Ssq b (Ssq b (x * b + y)) = x * b + y
  rw [OMA.R_oeis_a336744_R2.ssq_mul_add b x y hb hx hy, h,
    OMA.R_oeis_a336744_R2.ssq_mul_add b u v hb hu hv, k]

/-- Two arithmetic progressions modulo 17. -/
def H1 : Prop :=
  ∀ b : ℕ, b % 17 = 8 ∨ b % 17 = 15 → ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

/-- Two arithmetic progressions modulo 53. -/
def H2 : Prop :=
  ∀ b : ℕ, b % 53 = 24 ∨ b % 53 = 42 → ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

/-- Two quadratic families with positive parameter. -/
def H3 : Prop :=
  ∀ b : ℕ, (∃ j : ℕ, b = 2 * (j+1)^2 + 6 ∨ b = 6 * (j+1)^2 + 30) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

/-- Only the remaining even bases of the first prime branch of R2. -/
def H4 : Prop :=
  ∀ b : ℕ, b % 2 = 0 → b % 4 = 2 → 6 ≤ b → Nat.Prime (b ^ 2 + 1) →
    b % 17 ≠ 8 → b % 17 ≠ 15 → b % 53 ≠ 24 → b % 53 ≠ 42 →
    (∀ j : ℕ, b ≠ 2 * (j+1)^2 + 6 ∧ b ≠ 6 * (j+1)^2 + 30) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a336744_R2.H1 := by
  intro h1 h2 h3 h4 b he hr hb hp
  by_cases h : b % 17 = 8 ∨ b % 17 = 15
  · exact h1 b h
  by_cases k : b % 53 = 24 ∨ b % 53 = 42
  · exact h2 b k
  by_cases q : ∃ j : ℕ, b = 2 * (j+1)^2 + 6 ∨ b = 6 * (j+1)^2 + 30
  · exact h3 b q
  exact h4 b he hr hb hp (not_or.mp h).1 (not_or.mp h).2
    (not_or.mp k).1 (not_or.mp k).2 fun j => not_or.mp (fun a => q ⟨j,a⟩)

end OMA.R_oeis_a336744_R2_H1_R1
