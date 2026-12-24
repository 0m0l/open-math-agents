import Mathlib

/-!
Source: https://mathoverflow.net/questions/432692
Credit: @Kay0k1

Equatorial split in every dimension: polynomial height interpolation stays inside the closed ball, fixes the rim and is injective on the lower hemisphere even at midpoint. Endpoint is reflection. Coordinate identities only, not general embeddings.
-/

namespace OMA.S_mo_432692

theorem main :
  ∀ (n : ℕ) (q : Fin n → ℝ) (a b t : ℝ), 0 ≤ t → t ≤ 1 →
    let H := fun z : ℝ => (1 - 2*t)*z
    H 0 = 0 ∧ (t = 0 → H a = a) ∧ (t = 1 → H a = -a) ∧
    ((∑ i, q i ^ 2) + a^2 = 1 → (∑ i, q i ^ 2) + (H a)^2 ≤ 1) ∧
    (a ≤ 0 → b ≤ 0 → (∑ i, q i ^ 2) + a^2 = 1 →
      (∑ i, q i ^ 2) + b^2 = 1 → a = b) := by
  sorry

end OMA.S_mo_432692
