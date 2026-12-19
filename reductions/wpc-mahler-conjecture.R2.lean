import OMAStatements.S_wpc_mahler_conjecture

/-!
Splits Mahler's volume-product conjecture across even dimensions (`n = 2 * k`, `H1`)
and odd dimensions (`n = 2 * k + 1`, `H2`).
-/

namespace OMA.R_wpc_mahler_conjecture_R2

open MeasureTheory OMA.S_wpc_mahler_conjecture

/-- Mahler's conjecture in even dimensions `n = 2 * k`. -/
def H1 : Prop :=
  ∀ (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin (2 * k)))),
    IsConvexBody K → (∀ x ∈ K, -x ∈ K) →
    (4 : ENNReal) ^ (2 * k) / ((2 * k).factorial : ENNReal) ≤ volume K * volume (polarBody K)

/-- Mahler's conjecture in odd dimensions `n = 2 * k + 1`. -/
def H2 : Prop :=
  ∀ (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin (2 * k + 1)))),
    IsConvexBody K → (∀ x ∈ K, -x ∈ K) →
    (4 : ENNReal) ^ (2 * k + 1) / ((2 * k + 1).factorial : ENNReal) ≤
      volume K * volume (polarBody K)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_mahler_conjecture.main := by
  intro h1 h2 n K hK hsym
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact h1 k K hK hsym
  · exact h2 k K hK hsym

end OMA.R_wpc_mahler_conjecture_R2
