import OMAReductions.R_oeis_a393024_R1

/-!
# A393024 square-shift reduction via one finite residual interval

For square roots from 3683 through 117328, shift 32 moves every residual
into the common interval [234656, 20000000]. For larger square roots through
9882673, shift 0 already works on residuals at least 234656, and shift 1
moves all smaller residuals into the same interval.

This compresses the bounded part to one list-representation check per
integer in the interval, without checking every square-root and remainder
pair. The choice of lower endpoint builds on @Deldor14's desk computation
for the square-shift reduction by @drdedge.
-/

namespace OMA.R_oeis_a393024_R1_H3_R1

/-- The small square roots before the common residual interval applies. -/
def H1 : Prop :=
  ∀ q r : ℕ, 64 ≤ q → q < 3683 → r ≤ 2 * q →
    ∃ h : ℕ, h ≤ 32 ∧ (∃ (u : Fin 2) (l : List (ℕ × ℕ)),
      (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
      u.val + (l.map (fun p => p.1 ^ p.2)).sum = r + h * (2 * q - h))

/-- The single bounded interval needed for all intermediate square roots. -/
def H2 : Prop :=
  ∀ t : ℕ, 234656 ≤ t → t ≤ 20000000 →
    (∃ (u : Fin 2) (l : List (ℕ × ℕ)),
      (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
      u.val + (l.map (fun p => p.1 ^ p.2)).sum = t)

/-- The square-root tail beyond the bounded interval coverage. -/
def H3 : Prop :=
  ∀ q r : ℕ, 9882673 < q → r ≤ 2 * q →
    ∃ h : ℕ, h ≤ 32 ∧ (∃ (u : Fin 2) (l : List (ℕ × ℕ)),
      (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
      u.val + (l.map (fun p => p.1 ^ p.2)).sum = r + h * (2 * q - h))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a393024_R1.H3 := by
  intro small block large q r hq hr
  by_cases hsmall : q < 3683
  · exact small q r hq hsmall hr
  by_cases hlarge : 9882673 < q
  · exact large q r hlarge hr
  by_cases hmid : q ≤ 117328
  · refine ⟨32, by decide, block (r + 32 * (2 * q - 32)) ?_ ?_⟩ <;> omega
  by_cases hrem : 234656 ≤ r
  · refine ⟨0, by decide, ?_⟩
    simpa only [zero_mul, add_zero] using block r hrem (by omega)
  · refine ⟨1, by decide, block (r + 1 * (2 * q - 1)) ?_ ?_⟩ <;> omega

end OMA.R_oeis_a393024_R1_H3_R1
