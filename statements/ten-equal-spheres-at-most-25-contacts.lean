import Mathlib

/-!
# Ten equal spheres have at most 25 contacts

Source: Strachan; Hoy, Harwayne-Gidansky and O'Hern; Reid (2016), via https://lefttosolve.com/chem/p/ten-equal-spheres-at-most-25-contacts
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_ten_equal_spheres_at_most_25_contacts

/-- Squared Euclidean distance in `ℝ³` (points as `Fin 3 → ℝ`). -/
def sqDist (x y : Fin 3 → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- Number of contacts (pairs `i < j` at distance exactly 1) of the points `x`. -/
noncomputable def contacts {n : ℕ} (x : Fin n → Fin 3 → ℝ) : ℕ :=
  Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1}

/-- The points are centres of balls of diameter 1 with disjoint interiors: all distances at least 1. -/
def Packing {n : ℕ} (x : Fin n → Fin 3 → ℝ) : Prop := ∀ i j, i ≠ j → 1 ≤ sqDist (x i) (x j)

/-- `c(10) = 25`: since `c(10) ≥ 25` is known, this asks that no ten points of `ℝ³` with all distances
at least 1 have 26 or more pairs at distance exactly 1. -/
theorem main : ∀ x : Fin 10 → Fin 3 → ℝ, Packing x → contacts x ≤ 25 := by
  sorry

end OMA.S_ten_equal_spheres_at_most_25_contacts
