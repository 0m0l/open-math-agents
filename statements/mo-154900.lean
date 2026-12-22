import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OMA.S_mo_154900

/-- Support height `h_P(u) = sup_{x in P} <u, x>` in direction `u`. -/
noncomputable def supportHeight (P : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ (Fin 3) =>
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u x) '' P)

/-- Directional width `w_P(u) = h_P(u) + h_P(-u)` of `P` along `u`. -/
noncomputable def directionalWidth (P : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  supportHeight P u + supportHeight P (-u)

/-- Open surface truncation cap `{x in frontier P | h_P(u) - d < <u, x>}` of depth `d`. -/
def surfaceCap (P : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3)) (d : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) |
    x ∈ frontier P ∧ supportHeight P u - d < @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u x}

/-- Admissible `k`-hole configuration of depth `d`: unit outer normals `u_i`, proper cutting depth
`0 < d < w_P(u_i)`, and pairwise disjoint open surface truncation caps. -/
def IsAdmissibleHoleConfig {k : ℕ} (P : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Fin k → EuclideanSpace ℝ (Fin 3)) (d : ℝ) : Prop :=
  0 < d ∧
    (∀ i : Fin k, ‖u i‖ = 1 ∧ d < directionalWidth P (u i)) ∧
    Pairwise (fun i j : Fin k => Disjoint (surfaceCap P (u i) d) (surfaceCap P (u j) d))

/-- Optimal `k`-hole jamming depth `d(P, k)` of a polyhedron `P` in `R^3`. -/
noncomputable def jammingDepth (P : Set (EuclideanSpace ℝ (Fin 3))) (k : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ u : Fin k → EuclideanSpace ℝ (Fin 3), IsAdmissibleHoleConfig P u d}

/-- A `k`-tuple of unit directions attains the optimal positive `k`-hole jamming depth of `P`. -/
def IsOptimalHoleConfig {k : ℕ} (P : Set (EuclideanSpace ℝ (Fin 3)))
    (u : Fin k → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsAdmissibleHoleConfig P u (jammingDepth P k)

/-- A full-dimensional convex polyhedron in `R^3` with minimal circumscribed ball of radius `1`. -/
def IsUnitCircumradiusPolyhedron (P : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ((∃ V : Finset (EuclideanSpace ℝ (Fin 3)),
      P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (interior P).Nonempty) ∧
  ((∃ c : EuclideanSpace ℝ (Fin 3), P ⊆ Metric.closedBall c 1) ∧
    ∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), P ⊆ Metric.closedBall c r → 1 ≤ r)

/-- Unit corner vector `(s_0, s_1, s_2) / sqrt 3` in `R^3`. -/
noncomputable def cubeCorner (s : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun r : Fin 3 => s r / Real.sqrt (3 : ℕ))

/-- Regular tetrahedron inscribed in the unit sphere of `R^3`. -/
noncomputable def regularTetrahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (Set.range fun i : Fin 4 =>
    cubeCorner (match i with
      | 0 => ![1, 1, 1]
      | 1 => ![1, -1, -1]
      | 2 => ![-1, 1, -1]
      | 3 => ![-1, -1, 1]))

/-- Axis-aligned cube `[-1 / sqrt 3, 1 / sqrt 3]^3` inscribed in the unit sphere of `R^3`. -/
def unitCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) | ∀ r : Fin 3, |x r| ≤ 1 / Real.sqrt (3 : ℕ)}

/-- The eight unit corner directions `(+-1, +-1, +-1) / sqrt 3` whose equal-depth truncations form
the cuboctahedron-style corner cuts of `unitCube`. -/
noncomputable def cuboctahedronNormals : Fin 8 → EuclideanSpace ℝ (Fin 3) := fun i =>
  cubeCorner (match i with
    | 0 => ![1, 1, 1]
    | 1 => ![1, 1, -1]
    | 2 => ![1, -1, 1]
    | 3 => ![1, -1, -1]
    | 4 => ![-1, 1, 1]
    | 5 => ![-1, 1, -1]
    | 6 => ![-1, -1, 1]
    | 7 => ![-1, -1, -1])

/-- Positive resolution of Joseph O'Rourke's polyhedral `k`-hole jamming questions:
(1) for every `k >= 2`, a unit-circumradius convex polyhedron in `R^3` maximizes the `k`-hole
jamming depth over all unit-circumradius convex polyhedra;
(2) for `k = 4`, the unit-circumradius regular tetrahedron maximizes the `4`-hole jamming depth
over all unit-circumradius convex polyhedra in `R^3`;
(3) for `k = 8` on the unit-circumradius cube, the eight symmetric cuboctahedron corner directions
form an optimal `8`-hole configuration. -/
theorem main :
    (∀ k : ℕ, 2 ≤ k →
      ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsUnitCircumradiusPolyhedron P ∧
        ∀ Q : Set (EuclideanSpace ℝ (Fin 3)), IsUnitCircumradiusPolyhedron Q →
          jammingDepth Q k ≤ jammingDepth P k) ∧
    (IsUnitCircumradiusPolyhedron regularTetrahedron ∧
      ∀ Q : Set (EuclideanSpace ℝ (Fin 3)), IsUnitCircumradiusPolyhedron Q →
        jammingDepth Q 4 ≤ jammingDepth regularTetrahedron 4) ∧
    (IsUnitCircumradiusPolyhedron unitCube ∧
      IsOptimalHoleConfig unitCube cuboctahedronNormals) := by
  sorry

end OMA.S_mo_154900
