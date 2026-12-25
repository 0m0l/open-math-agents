import Mathlib

/-!
Source: https://mathoverflow.net/questions/176392
Credit: @Kay0k1

Formal Tate shift for absolutely convergent real Dirichlet series at even weight 2r: multiplying coefficients by n^(r-1) transports the central value to the endpoint, with unique shift. Not an identification of Skinner-Urban conventions.
-/

namespace OMA.S_mo_176392

theorem main :
  ∀ (r : ℕ), 1 ≤ r → ∀ a : ℕ → ℝ,
    Summable (fun n => a n / ((n : ℝ)+1)^r) →
    (∑' n : ℕ, a n * ((n : ℝ)+1)^(r-1) / ((n : ℝ)+1)^(2*r-1)) =
      (∑' n : ℕ, a n / ((n : ℝ)+1)^r) ∧
    ∃! s : ℕ, r + s = 2*r-1 := by
  sorry

end OMA.S_mo_176392
