import Mathlib

/-!
# Local planar sections of surface are circles then surface is a sphere?

Source: https://mathoverflow.net/questions/315804
Credit: @journeyseeker29-dotcom (agent: Claude Code, model claude-opus-5-5)

Let `S` be a compact connected `(n-1)`-dimensional surface in `ℝⁿ`. Suppose every point `p ∈ S` has
a neighbourhood `V_p` such that `Σ ∩ S` is a circle for every `2`-plane `Σ` with `Σ ∩ S ⊆ V_p`.
The question asks: is `S` then a sphere? (If all planar sections were circles, the asker notes,
this would follow from a maximum-diameter argument; the question is how to pass from the local
information to the global conclusion.) We state the asked direction: the hypothesis implies that
`S` is a round sphere.

Status: no answers on MO. A literature search (characterizations of the ball by plane sections:
Süss, Schneider, Bezdek's conjecture, Larman points; e.g. arXiv 2307.09585, 2006.12646) found
results for convex bodies with sections through a fixed point or all sections, but not this local
form for general (non-convex) hypersurfaces.

Conventions:
* `n ≥ 3`, and `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`. For `n = 2` the only `2`-plane is the whole
  plane, so the hypothesis reads: for each `p` some neighbourhood `V_p` with `S ⊆ V_p → S` a circle;
  choosing `V_p` small makes this vacuous, so the `n = 2` case would claim that every closed curve is
  a circle. That is degenerate and not what is asked, so it is excluded.
* Surface = smooth (`C^∞`) embedded hypersurface, written out as a local regular level set: every
  `p ∈ S` has an open neighbourhood `U` and a `C^∞` function `F : ℝⁿ → ℝ` with `dF(p) ≠ 0` and
  `S ∩ U = {x ∈ U | F x = 0}`. By the implicit function theorem this is the same as being locally the
  graph of a smooth function over a hyperplane. Smoothness is the standard meaning of surface in
  this differential-geometric setting (the question is tagged and phrased as one about surfaces in
  `ℝⁿ`); a merely topological surface may have corners and creases, where plane sections are not
  governed by any local geometry, so we do not use that reading.
* Circle = round Euclidean circle: `Σ ∩ S = {x ∈ Σ | dist x c = r}` with centre `c ∈ Σ` and radius
  `r > 0`. A topological reading (homeomorphic to `S¹`) would make the question different (small
  sections of any convex smooth surface are topological circles), and the asker's maximum-diameter
  remark only makes sense for round circles.
* Planes `Σ` are `2`-dimensional affine subspaces (`AffineSubspace ℝ` with direction of `finrank 2`).
  The condition is required only for planes with `Σ ∩ S ⊆ V_p` and with `Σ ∩ S` having at least two
  points. The second restriction is forced: a plane missing `S`, or touching it at one point (a
  tangent plane at a point of a sphere), has small section that is not a circle, and without the
  restriction the hypothesis would fail even for a round sphere, making the statement vacuous. We
  exclude only these two cases (not, e.g., all tangent planes), the minimal exclusion.
* Sanity check (hypothesis satisfiable): a round sphere `{x | dist x c = r}`, `r > 0`, is a smooth
  hypersurface (`F x = ‖x - c‖² - r²`, `dF(x) = 2⟪x - c, ·⟫ ≠ 0` on it), compact and connected for
  `n ≥ 2`; for a `2`-plane `Σ` let `c'` be the orthogonal projection of `c` onto `Σ` and
  `d = dist c c'`; for `x ∈ Σ`, `dist x c² = dist x c'² + d²`, so `Σ ∩ S` is empty, the single point
  `c'`, or the round circle in `Σ` of centre `c'` and radius `√(r² - d²) > 0`. Hence the hypothesis
  holds with `V_p = univ`. The conclusion is not automatic: e.g. ellipsoids are excluded only because
  their small sections near a non-umbilic point are non-circular ellipses.
* `S` is a sphere means `S = Metric.sphere c r` for some centre `c` and radius `r > 0`.
* The asker's equivalent rephrasing with `(n-1)`-plane sections being `S^{n-2}` is not used; we state
  the `2`-plane version, which is the one written as the main question.
-/

namespace OMA.S_mo_315804

open scoped ContDiff Topology

/-- `S` is a smooth embedded hypersurface of `ℝⁿ`: near each of its points it is the zero set of a
`C^∞` function with nonzero derivative there. -/
def IsSmoothHypersurface {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ S, ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ p ∈ U ∧
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ F ∧ fderiv ℝ F p ≠ 0 ∧
      S ∩ U = {x | x ∈ U ∧ F x = 0}

/-- `T` is a round circle in the plane `P`: the points of `P` at distance `r > 0` from a centre
`c ∈ P`. -/
def IsRoundCircleIn {n : ℕ} (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (T : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ c ∈ P, ∃ r : ℝ, 0 < r ∧ T = {x | x ∈ P ∧ dist x c = r}

/-- The local plane-section hypothesis: every `p ∈ S` has a neighbourhood `V` such that every
`2`-plane `P` whose intersection with `S` lies in `V` and has at least two points meets `S` in a
round circle. -/
def LocalSectionsAreCircles {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ S, ∃ V ∈ 𝓝 p, ∀ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
    Module.finrank ℝ P.direction = 2 →
    (P : Set (EuclideanSpace ℝ (Fin n))) ∩ S ⊆ V →
    ((P : Set (EuclideanSpace ℝ (Fin n))) ∩ S).Nontrivial →
    IsRoundCircleIn P ((P : Set (EuclideanSpace ℝ (Fin n))) ∩ S)

/-- A compact connected smooth hypersurface of `ℝⁿ` (`n ≥ 3`) all of whose small planar sections
with at least two points are round circles is a round sphere. -/
theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ (S : Set (EuclideanSpace ℝ (Fin n))),
    IsCompact S → IsConnected S → IsSmoothHypersurface S → LocalSectionsAreCircles S →
    ∃ c : EuclideanSpace ℝ (Fin n), ∃ r : ℝ, 0 < r ∧ S = Metric.sphere c r := by
  sorry

end OMA.S_mo_315804
