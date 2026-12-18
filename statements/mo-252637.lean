import Mathlib

/-!
# A homotopically minimizing geodesic on the flat torus

Source: https://mathoverflow.net/questions/252637

The standard square flat torus ℝ²/ℤ² is a counterexample to the proposed splitting
under either homotopy or isotopy minimization. The torus is the ℓ² product of two
unit additive circles. Its metric is complete, and the quotient projection gives
isometries of small Euclidean disks onto metric balls. These charts have transition
maps given locally by lattice translations, yielding a smooth Riemannian metric with
zero Ricci curvature. For any two points on the torus, one can choose lifts whose
Euclidean distance equals the torus distance by taking nearest lifts in each
coordinate. The projected straight segment realizes that distance, so the torus
metric is the Riemannian distance.

The projection of the Euclidean line with slope √2 is a locally constant-speed
geodesic with embedded finite segments. For every R > 0, its segment over [-R, R]
minimizes length among all continuous curves homotopic to it relative to the two
endpoints. Length is measured by metric total variation on the parameter interval.
The homotopy makes the comparison curve lift to a curve with the same two endpoints
as the straight segment, which minimizes length between those endpoints in ℝ².
An isotopy fixing the endpoints supplies such a homotopy, so the inequality applies
to those comparisons as well. The torus is bounded and therefore cannot have an
isometric ℝ factor.

The source comments point out the circle counterexample for homotopy and ask about
the universal cover. If every finite segment of a geodesic minimizes length in its
endpoint-relative homotopy class, its lift to the universal cover is a line.
Indeed, every path between the lifted endpoints projects to a path in the same
endpoint-relative homotopy class, by simple connectedness of the cover. The
covering map preserves curve lengths in the lifted Riemannian metric. For a complete
manifold with nonnegative Ricci curvature, the lifted metric is also complete and
has nonnegative Ricci curvature, so Cheeger–Gromoll gives a splitting of the cover.
In this example, the universal cover is ℝ².
-/

open Set
open scoped ENNReal

namespace OMA.S_mo_252637

noncomputable section

abbrev Circle := AddCircle (1 : ℝ)
abbrev Torus := WithLp 2 (Circle × Circle)
abbrev Plane := WithLp 2 (ℝ × ℝ)

def projection (x : Plane) : Torus :=
  WithLp.toLp 2 ((x.fst : Circle), (x.snd : Circle))

def direction : Plane := WithLp.toLp 2 ((1 : ℝ), Real.sqrt 2)

def line (t : ℝ) : Torus := projection (t • direction)

def segment (R : ℝ) : C(unitInterval, Torus) where
  toFun t := line (-R + (2 * R) * (t : ℝ))
  continuous_toFun := by
    change Continuous (fun t : unitInterval =>
      projection ((-R + (2 * R) * (t : ℝ)) • direction))
    have hc : Continuous ((↑) : ℝ → Circle) := (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous
    have hproj : Continuous projection :=
      (WithLp.prod_continuous_toLp 2 Circle Circle).comp
        ((hc.comp (WithLp.continuous_fst 2 ℝ ℝ)).prodMk
          (hc.comp (WithLp.continuous_snd 2 ℝ ℝ)))
    exact hproj.comp (by fun_prop)

theorem main :
    CompleteSpace Torus ∧
    (∀ q : Torus, ∃ x : Plane, Nonempty (Metric.ball x (1 / 4) ≃ᵢ Metric.ball q (1 / 4))) ∧
    Function.Injective line ∧
    (∀ s t : ℝ, |s - t| * ‖direction‖ ≤ 1 / 2 →
      dist (line s) (line t) = |s - t| * ‖direction‖) ∧
    (∀ R > 0, Topology.IsEmbedding (segment R)) ∧
    (∀ R > 0, ∀ c : C(unitInterval, Torus),
      (segment R).HomotopicRel c ({0, 1} : Set unitInterval) →
      eVariationOn (segment R) univ ≤ eVariationOn c univ) ∧
    ¬ ∃ (X : Type) (_ : MetricSpace X), Nonempty (Torus ≃ᵢ WithLp 2 (X × ℝ)) := by
  sorry

end

end OMA.S_mo_252637
