import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-!
# Icosahedral rotation of the hyperkähler structures on a K3 surface

Source: https://mathoverflow.net/questions/186582
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We formulate the icosahedral case of the question for K3 surfaces. By the
Riemannian Torelli theorem for K3 surfaces, a smooth hyperkähler metric is
represented by an oriented positive three-plane whose orthogonal complement
contains no square −2 lattice vector. Its rotation image is the restriction
of the orientation-preserving integral stabilizer to that plane.
-/

namespace OMA.S_mo_186582

open Matrix

/-- The negative E₈ Cartan matrix, with the branch at vertex 2. -/
def e8Entry (i j : ℕ) : ℤ :=
  if i = j then -2
  else if (i < 7 ∧ j < 7 ∧ (i + 1 = j ∨ j + 1 = i)) ∨
      (i = 2 ∧ j = 7) ∨ (i = 7 ∧ j = 2) then 1
  else 0

/-- The K3 lattice in the basis of E₈(−1)² ⊕ U³. -/
def gram : Matrix (Fin 22) (Fin 22) ℤ := fun i j =>
  if i.val < 8 ∧ j.val < 8 then e8Entry i.val j.val
  else if 8 ≤ i.val ∧ i.val < 16 ∧ 8 ≤ j.val ∧ j.val < 16 then
    e8Entry (i.val - 8) (j.val - 8)
  else if 16 ≤ i.val ∧ 16 ≤ j.val ∧ i.val / 2 = j.val / 2 ∧ i ≠ j then 1
  else 0

abbrev Frame := Matrix (Fin 22) (Fin 3) ℝ

/-- The restrictions to the framed plane of lattice isometries preserving
the plane and its orientation. -/
def rotationImage (P : Frame) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {R | R.det = 1 ∧ ∃ A : (Matrix (Fin 22) (Fin 22) ℤ)ˣ,
    (A : Matrix (Fin 22) (Fin 22) ℤ)ᵀ * gram * A = gram ∧
    ((A : Matrix (Fin 22) (Fin 22) ℤ).map Int.cast) * P = P * R}

theorem main :
    ∃ (P : Frame)
      (ρ : alternatingGroup (Fin 5) →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ),
      Pᵀ * (gram.map Int.cast) * P = (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      (∀ r : Fin 22 → ℤ, dotProduct r (gram *ᵥ r) = -2 →
        (Pᵀ *ᵥ ((gram.map Int.cast) *ᵥ fun i => (r i : ℝ))) ≠ 0) ∧
      Function.Injective ρ ∧
      rotationImage P = Set.range (fun g => (ρ g : Matrix (Fin 3) (Fin 3) ℝ)) := by
  sorry

end OMA.S_mo_186582
