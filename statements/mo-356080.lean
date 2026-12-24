import Mathlib

/-!
Source: https://mathoverflow.net/questions/356080
Credit: @Kay0k1

Two-point discrete X and integral coefficients: compute the separability splitting on the four coordinates of the tensor square of the function ring. It splits multiplication as a bimodule map, the algebraic Hochschild calculation input, not a computation of spectral THH.
-/

namespace OMA.S_mo_356080

theorem main :
  ∃ s : (Bool → ℤ) → Bool → Bool → ℤ,
    (∀ f i, s f i i = f i) ∧ (∀ f g, s (f+g) = s f + s g) ∧
    (∀ a f b i j, s (a*f*b) i j = a i * s f i j * b j) ∧
    (∀ f i j, i ≠ j → s f i j = 0) := by
  sorry

end OMA.S_mo_356080
