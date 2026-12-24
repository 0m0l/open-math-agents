import OMAReductions.R_mo_264083_R1

/-!
Split `mo-264083.R1.H2` (`7 ≤ n`) into:
- `H1`: dimension seven (`n = 7`).
- `H2`: dimension at least eight (`8 ≤ n`).
-/

namespace OMA.R_mo_264083_R1_H2_R1

open OMA.S_mo_264083 (ChartPair SphereMetric CurvatureSign SmoothTopologyPath)

/-- Dimension seven (`n = 7`). -/
def H1 : Prop :=
  ∀ g : ChartPair 7, SphereMetric g → CurvatureSign g false →
    (¬ ∃ w : Bool → OMA.S_mo_264083.Point 7 → ℝ,
      ∀ c x, g c x = Real.exp (-2 * w c x) • (1 : Matrix (Fin 7) (Fin 7) ℝ)) →
    ∃ path : unitInterval → ChartPair 7,
      path 0 = g ∧ SmoothTopologyPath path ∧
      (∀ t, SphereMetric (path t) ∧ CurvatureSign (path t) false) ∧
      CurvatureSign (path 1) true

/-- Dimension at least eight (`8 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 8 ≤ n → ∀ g : ChartPair n, SphereMetric g → CurvatureSign g false →
    (¬ ∃ w : Bool → OMA.S_mo_264083.Point n → ℝ,
      ∀ c x, g c x = Real.exp (-2 * w c x) • (1 : Matrix (Fin n) (Fin n) ℝ)) →
    ∃ path : unitInterval → ChartPair n,
      path 0 = g ∧ SmoothTopologyPath path ∧
      (∀ t, SphereMetric (path t) ∧ CurvatureSign (path t) false) ∧
      CurvatureSign (path 1) true

theorem main : H1 → H2 → OMA.R_mo_264083_R1.H2 := by
  intro h1 h2 n hn g hg hk hc
  by_cases h7 : n = 7
  · subst n
    exact h1 g hg hk hc
  · exact h2 n (by omega) g hg hk hc

end OMA.R_mo_264083_R1_H2_R1
