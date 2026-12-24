import Mathlib

/-!
# The common-axis conjecture for optimally nested coprime regular polygons

Source: https://people.math.sc.edu/dilworth/preprints_files/croftproblemJOGpublished.pdf#page=21 (Section 9, the conjecture stated after Assumption 9.1)

S. J. Dilworth and S. R. Mane, On a problem of Croft on optimally nested regular polygons,
J. Geom. (2011). Croft's problem: A and B are regular coplanar polygons with m and n sides,
A lies inside the closed polygon B, and one maximises (area A)/(area B); equivalently, one looks
for the largest regular m-gon A contained in a fixed regular n-gon B. For coprime m and n,
Section 9 states as a conjecture, without proof: the largest A in B always shares a symmetry
axis with B, and its centre lies on that common symmetry axis. In the words of the problem
page: let m, n ≥ 3 be coprime; among all regular m-gons contained in a fixed regular n-gon, take
any one with greatest area; then the two polygons share a line of reflection symmetry, and the
centre of the inner polygon lies on that line.

Conventions:
- The plane is ℂ. A regular m-gon is the closed region `regularPolygon m c w`, the convex hull
  of the m points c + w * exp (2πik/m), k = 0, …, m - 1, with w ≠ 0: its centre is c, its
  circumradius is ‖w‖, and the argument of w fixes its rotation. Every closed regular m-gon
  of the plane has this form.
- Contained in is inclusion of closed regions, A ⊆ B (the source: A lies inside (closed) B),
  so A may touch the boundary of B.
- Area is the Lebesgue measure `MeasureTheory.volume` on ℂ. `IsLargestInside m B c w` says that
  the regular m-gon with parameters c, w lies in B and that its area is at least the area of
  every regular m-gon contained in B. The statement covers every such maximiser (take any one);
  that a maximiser exists is a compactness fact and not part of the claim.
- The fixed n-gon B is arbitrary: any centre c₀ and any w₀ ≠ 0 (the source normalises B to
  unit circumradius without loss of generality).
- A shared line of reflection symmetry is a line `affineSpan ℝ {p, q}` with p ≠ q whose
  reflection `EuclideanGeometry.reflection` maps A onto A and B onto B; the conclusion also
  asks that the centre c of A lie on that line, as the source states.
- The hypotheses 3 ≤ m, 3 ≤ n and `Nat.Coprime m n` are those of the conjecture (ℕ contains 0,
  so the lower bounds are explicit). The claim is the positive one, as the source conjectures.

Not stated here: the rest of the conjectured solution in Section 9 (the optimal orientation
θ = 0 or θ = Δ = π/(mn), the radius formulas (9.4) to (9.7), uniqueness of the optimal polygon
up to symmetry, the points of contact) and Assumption 9.1, from which the source derives it.

Credit: @cenyejinxi
-/

namespace OMA.S_croft_optimal_axis

/-- Vertex `k` of the regular `m`-gon with centre `c` and a vertex at `c + w`:
the point `c + w * exp (2πik/m)`. -/
noncomputable def vertex (m : ℕ) (c w : ℂ) (k : ℕ) : ℂ :=
  c + w * Complex.exp (2 * Real.pi * Complex.I * k / m)

/-- The closed region of the regular `m`-gon with centre `c`, circumradius `‖w‖` and a vertex
at `c + w`: the convex hull of its `m` vertices (a regular polygon when `w ≠ 0` and `3 ≤ m`). -/
noncomputable def regularPolygon (m : ℕ) (c w : ℂ) : Set ℂ :=
  convexHull ℝ (Set.range fun k : Fin m => vertex m c w k)

/-- The regular `m`-gon with centre `c` and a vertex at `c + w` (`w ≠ 0`) lies in `B` and has
the greatest area among all regular `m`-gons contained in `B`. -/
def IsLargestInside (m : ℕ) (B : Set ℂ) (c w : ℂ) : Prop :=
  w ≠ 0 ∧ regularPolygon m c w ⊆ B ∧
    ∀ c' w' : ℂ, w' ≠ 0 → regularPolygon m c' w' ⊆ B →
      MeasureTheory.volume (regularPolygon m c' w') ≤
        MeasureTheory.volume (regularPolygon m c w)

/-- For coprime `m, n ≥ 3`, every regular `m`-gon of greatest area inside a regular `n`-gon
shares a line of reflection symmetry with it, and the centre of the `m`-gon lies on that line. -/
theorem main : ∀ m n : ℕ, 3 ≤ m → 3 ≤ n → Nat.Coprime m n →
    ∀ c₀ w₀ : ℂ, w₀ ≠ 0 → ∀ c w : ℂ, IsLargestInside m (regularPolygon n c₀ w₀) c w →
      ∃ p q : ℂ, p ≠ q ∧
        EuclideanGeometry.reflection (affineSpan ℝ {p, q}) '' regularPolygon m c w =
          regularPolygon m c w ∧
        EuclideanGeometry.reflection (affineSpan ℝ {p, q}) '' regularPolygon n c₀ w₀ =
          regularPolygon n c₀ w₀ ∧
        c ∈ affineSpan ℝ {p, q} := by
  sorry

end OMA.S_croft_optimal_axis
