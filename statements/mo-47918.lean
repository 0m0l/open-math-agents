import Mathlib

/-! # Nonlinear circle fit with known radius
Source: https://mathoverflow.net/questions/47918 -/

namespace OMA.S_mo_47918

open scoped BigOperators
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Geometric least squares for a circle of center `c` and prescribed radius `r`. -/
def loss {m : ℕ} (p : Fin m → Plane) (r : ℝ) (c : Plane) : ℝ :=
  ∑ i, (dist c (p i) - r)^2

def meshIndices (B : ℝ) (n : ℕ) : Finset (ℤ × ℤ) :=
  let I := Finset.Icc (⌊-B * n⌋ : ℤ) (⌊B * n⌋ : ℤ)
  I ×ˢ I

def meshPoint (a : Plane) (n : ℕ) (j : ℤ × ℤ) : Plane :=
  a + WithLp.toLp 2 ![(j.1 : ℝ) / n, (j.2 : ℝ) / n]

/-- There is a global best-fit center, and a finite grid search gives an explicit
additive bound on the loss above the global optimum. -/
theorem main : ∀ (m : ℕ) (p : Fin m → Plane) (k : Fin m) (r : ℝ), 0 < r →
    let B := r + Real.sqrt (loss p r (p k))
    let A := 4 * ∑ i, (B + 1 + dist (p k) (p i) + r)
    (∃ c : Plane, dist c (p k) ≤ B ∧ ∀ x : Plane, loss p r c ≤ loss p r x) ∧
    ∀ n : ℕ, 0 < n → ∃ j ∈ meshIndices B n,
      (∀ l ∈ meshIndices B n, loss p r (meshPoint (p k) n j) ≤
        loss p r (meshPoint (p k) n l)) ∧
      ∀ x : Plane, loss p r (meshPoint (p k) n j) ≤ loss p r x + A / n := by
  sorry

end
end OMA.S_mo_47918
