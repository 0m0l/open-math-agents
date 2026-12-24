import Mathlib

/-!
# An irreducible lattice whose theta function has a zero in the upper half plane
Source: https://mathoverflow.net/questions/112295

The asker wants to know which full rank lattices `Λ ⊂ ℝ^d` have a zero-free theta function
`θ_Λ(τ) = ∑_{n ∈ Λ} exp(π i τ ‖n‖²)` on the upper half plane (Problem 1), and in particular
which *irreducible* ones (not an orthogonal direct sum of lower dimensional lattices) do
(Problem 2).  Reducible examples such as `ℤ^d` are zero-free.  Here we show that zero-freeness
does not hold for irreducible lattices in general: the hexagonal lattice
`Λ = ℤ (1,0) ⊕ ℤ (1/2, √3/2) ⊂ ℝ²` is irreducible (it is not `ℤ v ⊕ ℤ w` with `v ⊥ w`), and its
theta function vanishes at `τ = 1 + i/√3`, a point of the upper half plane.
-/

namespace OMA.S_mo_112295

open Complex

/-- The hexagonal lattice `ℤ (1,0) + ℤ (1/2, √3/2)` in the Euclidean plane. -/
noncomputable def hexLattice : AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
  (Submodule.span ℤ {(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)),
    (!₂[1 / 2, Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2))}).toAddSubgroup

/-- The theta function `θ_Λ(τ) = ∑_{n ∈ Λ} exp(π i τ ‖n‖²)` of a lattice. -/
noncomputable def theta (Λ : AddSubgroup (EuclideanSpace ℝ (Fin 2))) (τ : ℂ) : ℂ :=
  ∑' n : Λ, cexp (Real.pi * I * τ * ((‖(n : EuclideanSpace ℝ (Fin 2))‖ ^ 2 : ℝ) : ℂ))

theorem main :
    (¬ ∃ v w : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ w ≠ 0 ∧ inner ℝ v w = 0 ∧
        hexLattice = (Submodule.span ℤ {v, w}).toAddSubgroup) ∧
    ∃ τ : ℂ, 0 < τ.im ∧ theta hexLattice τ = 0 := by
  sorry

end OMA.S_mo_112295
