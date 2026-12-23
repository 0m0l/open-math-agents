import Mathlib

/-! Source: https://mathoverflow.net/questions/120593 -/

namespace OMA.S_mo_120593

def occurrences (N digit base : ℕ) : ℕ :=
  (if N = 0 then [0] else Nat.digits base N).count digit

def candidates (N digit : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N.sqrt) ∪
    ({2, N + 1, N - digit, N / digit, N / digit - 1} : Finset ℕ).filter (2 ≤ ·)

/-- To maximize digit occurrences, scan bases through the square root and at most five additional explicit candidates. -/
theorem main : ∀ N digit : ℕ, ∃ base ∈ candidates N digit, 2 ≤ base ∧
  ∀ b ≥ 2, occurrences N digit b ≤ occurrences N digit base := by sorry

end OMA.S_mo_120593
