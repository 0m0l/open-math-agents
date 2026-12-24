import Mathlib

/-! # Euler-Lagrange equations and Bellman's principle of optimality
Source: https://mathoverflow.net/questions/234844

Spatial dynamic programming uses a field on an open collar of a cut as its state,
rather than a single point. The value of a piece is the infimum of energies
compatible with this state and the prescribed exterior boundary data.
-/

namespace OMA.S_mo_234844
open MeasureTheory Set
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
noncomputable def energy {n : ℕ} (L : Space n → ℝ → (Space n →L[ℝ] ℝ) → ℝ)
    (D : Set (Space n)) (u : Space n → ℝ) : ℝ :=
  ∫ x in D, L x (u x) (fderiv ℝ u x)

/-- Bellman recursion and principle of optimality for multidimensional fields.
The two measurable pieces have open neighborhoods covering the ambient space.
The collar state on their overlap permits smooth gluing; `B` carries fixed data.
A global minimizer must minimize the second-piece energy at its collar state. -/
theorem main : ∀ {n : ℕ} (L : Space n → ℝ → (Space n →L[ℝ] ℝ) → ℝ)
    (D₁ D₂ U V B : Set (Space n)) (g : Space n → ℝ),
    MeasurableSet D₁ → MeasurableSet D₂ → Disjoint D₁ D₂ →
    IsOpen U → IsOpen V → U ∪ V = univ → D₁ ⊆ U → D₂ ⊆ V →
    let A := {u : Space n → ℝ | ContDiff ℝ 1 u ∧ EqOn u g B}
    let J₁ := energy L D₁
    let J₂ := energy L D₂
    let J := energy L (D₁ ∪ D₂)
    let S (u : Space n → ℝ) := {v ∈ A | EqOn v u (U ∩ V)}
    let W (u : Space n → ℝ) := sInf (J₂ '' S u)
    A.Nonempty →
    (∀ u ∈ A, IntegrableOn (fun x => L x (u x) (fderiv ℝ u x)) (D₁ ∪ D₂)) →
    BddBelow (J '' A) →
    (sInf (J '' A) = sInf ((fun u => J₁ u + W u) '' A)) ∧
    (∀ u ∈ A, (∀ w ∈ A, J u ≤ J w) → J₂ u = W u) := by sorry
end OMA.S_mo_234844
