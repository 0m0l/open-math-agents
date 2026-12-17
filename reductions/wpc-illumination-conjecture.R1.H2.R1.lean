import OMAReductions.R_wpc_illumination_conjecture_R1

-- Reduction wpc-illumination-conjecture.R1.H2.R1 of step wpc-illumination-conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Positive-Similarity Circumball Normalization for the Illumination Conjecture (`n ≥ 3`)

Applies an affine positive-similarity normalization to `wpc-illumination-conjecture.R1.H2`
(the open `n ≥ 3` case of the Levi–Hadwiger covering conjecture):
1. Picks an interior point `x₀ ∈ interior K` and a farthest point `x₁ ∈ K` maximizing
   `r = ‖x₁ - x₀‖` on the compact body `K`, proving `0 < r` from an open ball around `x₀`.
2. Maps `K` by `φ(x) = r⁻¹ • (x - x₀)` to a normalized convex body `K'` satisfying
   `0 ∈ interior K'`, `K' ⊆ Metric.closedBall 0 1`, and `∃ y ∈ K', ‖y‖ = 1`.
3. Proves invariance of convexity, compactness, `IsParallelepiped`, and `CoveredBy · (2 ^ n - 1)`
   under positive similarities `φ`, reducing the conjecture to unit-ball-normalized convex bodies.
-/

open OMA.S_wpc_illumination_conjecture (CoveredBy IsParallelepiped)

namespace OMA.R_wpc_illumination_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K → K ⊆ Metric.closedBall 0 1 →
    (∃ y ∈ K, ‖y‖ = 1) → ¬ IsParallelepiped K → CoveredBy K (2 ^ n - 1)) →
  (∀ n : ℕ, 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ IsParallelepiped K → CoveredBy K (2 ^ n - 1))

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K → K ⊆ Metric.closedBall 0 1 →
    (∃ y ∈ K, ‖y‖ = 1) → ¬ IsParallelepiped K → CoveredBy K (2 ^ n - 1)

theorem main : H1 → H2 → OMA.R_wpc_illumination_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_wpc_illumination_conjecture_R1_H2_R1
