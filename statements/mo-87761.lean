import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Real.Basic

/-!
# Implications of half-space percolation

Source https://mathoverflow.net/questions/87761

The geometric slicing condition in the question is compatible with a unique
infinite cluster. An argument for critical nonpercolation using uniqueness
and the slicing condition must therefore use additional probabilistic input.
In every dimension at least two, the configuration connects the entire lattice.
Fixing any nonzero real normal and any
offset, every cluster of its restriction to the closed half-space is finite.
Negating the normal and offset gives the other closed half-space, and a
restriction to a strict half-space can only decrease the clusters.

Keep all bonds within each cubical shell and one bond between each pair of
successive shells. Cycle the inter-shell bonds through the signed coordinate
directions. Every half-space misses arbitrarily distant bridge endpoints.

For any nearest-neighbor bond configuration, finiteness of the components in
both closed coordinate half-spaces forces every infinite self-avoiding path to
cross the dividing plane infinitely often in both directions. A tail confined
to one side would lie in a single finite component of that half-space.
-/

namespace OMA.S_mo_87761

abbrev Lattice (d : ℕ) := Fin d → ℤ

/-- Nearest neighbors differ by one in a single coordinate. -/
def Nearest {d : ℕ} (x y : Lattice d) : Prop :=
  ∃ i, (x i + 1 = y i ∨ y i + 1 = x i) ∧ ∀ j, j ≠ i → x j = y j

/-- The intersection of an affine Euclidean half-space with the lattice. -/
def HalfSpace {d : ℕ} (a : Fin d → ℝ) (c : ℝ) : Set (Lattice d) :=
  {x | ∑ i, a i * (x i : ℝ) ≤ c}

/-- All components of the restriction to `s` are finite. -/
def FiniteClustersOn {d : ℕ} (G : SimpleGraph (Lattice d)) (s : Set (Lattice d)) : Prop :=
  ∀ x : s, {y | (G.induce s).Reachable x y}.Finite

/-- After any index, the path crosses the plane `x i = t` from each strict side
to the other, leaving the plane by a nearest-neighbor edge. -/
def RepeatedCoordinateCrossings {d : ℕ} (G : SimpleGraph (Lattice d))
    (i : Fin d) (t : ℤ) : Prop :=
  ∀ p : ℕ → Lattice d, Function.Injective p → (∀ n, G.Adj (p n) (p (n + 1))) →
    ∀ N : ℕ,
      (∃ m ≥ N, ∃ n ≥ m, p m i < t ∧ p n i = t ∧ p (n + 1) i = t + 1) ∧
      (∃ m ≥ N, ∃ n ≥ m, t < p m i ∧ p n i = t ∧ p (n + 1) i = t - 1)

/-- Finite half-space components force repeated coordinate-plane crossings.
Cubical shells linked by single bonds give a connected spanning configuration
with finite components in every affine half-space. -/
theorem main :
    (∀ (d : ℕ) (G : SimpleGraph (Lattice d)), (∀ x y, G.Adj x y → Nearest x y) →
      ∀ (i : Fin d) (t : ℤ),
        FiniteClustersOn G {x | x i ≤ t} → FiniteClustersOn G {x | t ≤ x i} →
        RepeatedCoordinateCrossings G i t) ∧
    (∀ d : ℕ, 2 ≤ d → ∃ G : SimpleGraph (Lattice d), (∀ x y, G.Adj x y → Nearest x y) ∧
      G.Connected ∧ (Set.univ : Set (Lattice d)).Infinite ∧
      ∀ (a : Fin d → ℝ), a ≠ 0 → ∀ c : ℝ, FiniteClustersOn G (HalfSpace a c)) := by sorry

end OMA.S_mo_87761
