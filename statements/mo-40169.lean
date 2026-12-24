import Mathlib

/-!
Source: https://mathoverflow.net/questions/40169
Credit: @Kay0k1

Exact decision criterion for every unary length and real parameter c.
All iterates stay real, so the strict imaginary threshold forces a negative
product r*k, which is also sufficient via the empty subset. No general BSS classification.
-/

namespace OMA.S_mo_40169

noncomputable def orbit (c : ℝ) : ℕ → ℂ
  | 0 => 0
  | n+1 => orbit c n ^ 2 + (c : ℂ)

theorem main :
  ∀ (c r : ℝ) (k : ℕ),
    (∃ s : Finset (Fin k), r*k < ∑ i ∈ s, (orbit c (i.val+1)).re ∧
      r*k < ∑ i ∈ s, (orbit c (i.val+1)).im) ↔ r*k < 0 := by
  sorry

end OMA.S_mo_40169
