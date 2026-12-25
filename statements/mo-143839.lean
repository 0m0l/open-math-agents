import Mathlib

/-!
Source: https://mathoverflow.net/questions/143839
Credit: @Kay0k1

Exact strip count reduction for a finite indexed zero list up to height T (multiplicities allowed), assuming reflection of real parts about 6. Counts twice the left half plus central zeros, not an asymptotic for tau.
-/

namespace OMA.S_mo_143839

theorem main :
  ∀ (ι : Type) [Fintype ι] (r : ι → ℝ) (e : ι ≃ ι),
    (∀ i, 0 < r i ∧ r i < 12) → (∀ i, r (e i) = 12 - r i) →
    Fintype.card ι = 2 * (∑ i, if r i < 6 then 1 else 0) +
      (∑ i, if r i = 6 then 1 else 0) := by
  sorry

end OMA.S_mo_143839
