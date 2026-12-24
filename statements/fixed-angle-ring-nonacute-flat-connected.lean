import Mathlib

/-!
# Are all flat states of a closed fixed-angle chain with non-acute angles connected?

Source: Aloupis and ten coauthors (2002)
Problem page: https://lefttosolve.com/chemistry/p/fixed-angle-ring-nonacute-flat-connected
Credit: @nlhoahiep

A closed fixed-angle chain is given by edge lengths `l_1, …, l_m > 0` and angles `a_1, …, a_m`, `m ≥ 3`. A
configuration is a closed polygon `v_1, …, v_m` in `ℝ³` (indices modulo `m`) with `|v_{i+1} - v_i| = l_i`, angle `a_i`
at `v_i`, and no self-intersection (non-adjacent edges are disjoint, adjacent edges share only their common vertex). A
flat state is a configuration contained in a plane. Two flat states are connected if a continuous path of
configurations joins them, up to a rigid motion of `ℝ³`. Prove or disprove: if every `a_i` lies in `[π/2, π]`, any two
flat states are connected.

Formalisation: a configuration is the tuple of its vertices, and a dihedral motion is a path in the configuration space
(`JoinedIn`). Joining up to a rigid motion is the same as joining exactly: the orientation-preserving rigid motions form
a connected group acting on configurations, and a flat state is fixed by the reflection in its plane, so orientation-
reversing motions add nothing.
Vertices are indexed by `Fin m`, the next one being `finRotate m i`.
-/

namespace OMA.S_fixed_angle_ring_nonacute_flat_connected

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The edge `[v_i, v_{i+1}]`. -/
def edge {m : ℕ} (v : Fin m → E3) (i : Fin m) : Set E3 :=
  segment ℝ (v i) (v (finRotate m i))

/-- A configuration of the closed chain: lengths and angles are right, adjacent edges share only their common vertex and
non-adjacent edges are disjoint. -/
def IsConfiguration {m : ℕ} (l a : Fin m → ℝ) (v : Fin m → E3) : Prop :=
  (∀ i, dist (v i) (v (finRotate m i)) = l i) ∧
    (∀ i, EuclideanGeometry.angle (v ((finRotate m).symm i)) (v i) (v (finRotate m i)) = a i) ∧
    (∀ i j, finRotate m i = j → edge v i ∩ edge v j ⊆ {v j}) ∧
    ∀ i j, i ≠ j → finRotate m i ≠ j → finRotate m j ≠ i → Disjoint (edge v i) (edge v j)

/-- The configuration space. -/
def configurations {m : ℕ} (l a : Fin m → ℝ) : Set (Fin m → E3) :=
  {v | IsConfiguration l a v}

/-- A flat state: all vertices lie in a plane. -/
def IsFlat {k : ℕ} (v : Fin k → E3) : Prop :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤ 2

/-- Closed fixed-angle chains with all angles in `[π/2, π]` are flat-state connected. -/
theorem main : ∀ (m : ℕ) (l a : Fin m → ℝ), 3 ≤ m → (∀ i, 0 < l i) →
    (∀ i, Real.pi / 2 ≤ a i ∧ a i ≤ Real.pi) →
    ∀ v w, v ∈ configurations l a → w ∈ configurations l a → IsFlat v → IsFlat w →
      JoinedIn (configurations l a) v w := by
  sorry

end OMA.S_fixed_angle_ring_nonacute_flat_connected
