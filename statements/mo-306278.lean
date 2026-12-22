import Mathlib

open scoped Topology

namespace OMA.S_mo_306278

/-- The primitive on the universal cover of the torus. -/
noncomputable def F (p : ℝ × ℝ) : ℝ :=
  p.1 + Real.sqrt 2 * p.2 + Real.sin (2 * Real.pi * p.1) + Real.sin (2 * Real.pi * p.2)

/-- The gradient of `F`. -/
noncomputable def gradF (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 + 2 * Real.pi * Real.cos (2 * Real.pi * p.1),
   Real.sqrt 2 + 2 * Real.pi * Real.cos (2 * Real.pi * p.2))

/-- The Palais–Smale condition for a function on `ℝ × ℝ` with a given gradient. -/
def PalaisSmale (f : ℝ × ℝ → ℝ) (grad : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ x : ℕ → ℝ × ℝ,
    (∃ C : ℝ, ∀ n : ℕ, |f (x n)| ≤ C) →
    Filter.Tendsto (fun n : ℕ => grad (x n)) Filter.atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℝ × ℝ,
      Filter.Tendsto (fun n : ℕ => x (φ n)) Filter.atTop (𝓝 y)

/-- The primitive `F` does not satisfy the Palais–Smale condition. -/
theorem main : ¬ PalaisSmale F gradF := by
  sorry

end OMA.S_mo_306278
