import Mathlib

namespace OMA.S_mo_237181

open MeasureTheory Set

def weightedBox {n : ℕ} (w : Fin n → ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y | ∀ i : Fin n, |y i| ≤ r ^ w i}

theorem main :
    ∀ {n : ℕ} (w : Fin n → ℕ) (B : Set (Fin n → ℝ)) (a A ε : ℝ),
      0 ≤ a → 0 ≤ A → 0 ≤ ε →
      weightedBox w (a * ε) ⊆ B →
      B ⊆ weightedBox w (A * ε) →
      ENNReal.ofReal ((2 : ℝ) ^ n * a ^ (∑ i, w i) * ε ^ (∑ i, w i)) ≤ volume B ∧
      volume B ≤ ENNReal.ofReal ((2 : ℝ) ^ n * A ^ (∑ i, w i) * ε ^ (∑ i, w i)) := by
  sorry

end OMA.S_mo_237181
