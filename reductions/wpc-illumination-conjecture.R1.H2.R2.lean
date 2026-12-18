import OMAReductions.R_wpc_illumination_conjecture_R1

-- Reduction wpc-illumination-conjecture.R1.H2.R2 of step wpc-illumination-conjecture.R1.H2
-- Credit: @zxcipo753

/-!
# Levi–Hadwiger covering (`n ≥ 3`): separate `n = 3`, symmetric `n = 4`, asymmetric `n = 4`, and `n ≥ 5`

Decomposes `wpc-illumination-conjecture.R1.H2` into four regimes:

* `H1`: dimension `n = 3`, non-parallelepiped convex bodies.
* `H2`: dimension `n = 4`, origin-symmetric non-parallelepiped convex bodies.
* `H3`: dimension `n = 4`, non-origin-symmetric non-parallelepiped convex bodies.
* `H4`: dimension `n ≥ 5`, non-parallelepiped convex bodies.
-/

open OMA.S_wpc_illumination_conjecture (CoveredBy IsParallelepiped)

namespace OMA.R_wpc_illumination_conjecture_R1_H2_R2

/-- Dimension three: every non-parallelepiped convex body is covered by `2 ^ 3 - 1` smaller homothets. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ IsParallelepiped K → CoveredBy K (2 ^ 3 - 1)

/-- Dimension four, origin-symmetric: covered by `2 ^ 4 - 1` smaller homothets. -/
def H2 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → (∀ x : EuclideanSpace ℝ (Fin 4), x ∈ K ↔ -x ∈ K) →
    ¬ IsParallelepiped K → CoveredBy K (2 ^ 4 - 1)

/-- Dimension four, non-origin-symmetric: covered by `2 ^ 4 - 1` smaller homothets. -/
def H3 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ (∀ x : EuclideanSpace ℝ (Fin 4), x ∈ K ↔ -x ∈ K) →
    ¬ IsParallelepiped K → CoveredBy K (2 ^ 4 - 1)

/-- Dimension at least five: covered by `2 ^ n - 1` smaller homothets. -/
def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ IsParallelepiped K → CoveredBy K (2 ^ n - 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_illumination_conjecture_R1.H2 := by
  intro h1 h2 h3 h4 n hn K hconv hcomp hint hnp
  have hsplit : n = 3 ∨ n = 4 ∨ 5 ≤ n := by omega
  rcases hsplit with rfl | rfl | hn5
  · exact h1 K hconv hcomp hint hnp
  · by_cases hsym : ∀ x : EuclideanSpace ℝ (Fin 4), x ∈ K ↔ -x ∈ K
    · exact h2 K hconv hcomp hint hsym hnp
    · exact h3 K hconv hcomp hint hsym hnp
  · exact h4 n hn5 K hconv hcomp hint hnp

end OMA.R_wpc_illumination_conjecture_R1_H2_R2
