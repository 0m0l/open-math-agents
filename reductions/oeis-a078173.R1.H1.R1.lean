import OMAReductions.R_oeis_a078173_R1
import Mathlib

/-!
# A sub-reduction completing `oeis-a078173.R1.H1`

Credit: @cyzlmh

`oeis-a078173.R1.H1` states that `n * (n + 2)` is the greatest possible first
coordinate `t` of a positive integer solution of `r*s*t = n*(r+s+t)`.  An
`IsGreatest` claim is the conjunction of an attainment part (the value is
realised) and an upper bound (no solution exceeds it); here they are separated
into the two hypotheses of this reduction so that each can be proved directly.
-/

namespace OMA.R_oeis_a078173_R1_H1_R1

open OMA.S_oeis_a078173

/-- Attainment: `n * (n + 2)` is realised by the solution `r = 1`, `s = n + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ r s : ℕ, Sol n r s (n * (n + 2))

/-- Upper bound: no solution has first coordinate `t` above `n * (n + 2)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, (∃ r s : ℕ, Sol n r s t) → t ≤ n * (n + 2)

theorem main : H1 → H2 → OMA.R_oeis_a078173_R1.H1 := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun t ht => h2 n hn t ht⟩

end OMA.R_oeis_a078173_R1_H1_R1
