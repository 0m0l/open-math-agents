import Mathlib

/-!
# Isometric immersions of $S^2$ to $S^4$

Source by Piotr Hajlasz at https://mathoverflow.net/questions/302016
Credit: @evnsnclr

Edit 2 says that for some radius `r > 1` the round two-sphere of radius `r`
admits an isometric immersion with a self-intersection into the unit round
four-sphere. The Veronese example in the comment by j.c. gives a witness at
`r = √3`. See https://mathoverflow.net/questions/302016#comment752146_302016.

The round spheres in Edit 2 have their induced Euclidean Riemannian metrics.
In the statement, radial dilation `p ↦ r • p` represents the source sphere by
the unit two-sphere, so source tangent lengths are multiplied by `r`. The
differentials of the inclusions into Euclidean space measure these lengths.
Preservation of tangent lengths gives an injective differential and preserves
the metric by polarization. The question describes a self-intersection as
failure to be an embedding. For an immersion of a compact sphere into a
Hausdorff sphere, this is equivalent to two distinct points having equal images.
Hajlasz asks for at least `C²` regularity in his comment at
https://mathoverflow.net/questions/302016/302022#comment752343_302022.

Not stated here: The original unit-radius question remains open on the thread.
The radii `0 < r < 1` in Edit 2 are covered by Petrunin's separate construction.

Numerical controls for the Veronese witness used unit vectors `(1, 0, 0)` and
`(1, 2, 2) / 3`. At each point the trace-free symmetric matrix formula gave a
unit image and the same image at its antipode. For two independent tangent
vectors and their sum, the image tangent length agreed with `√3` times the
unit-sphere tangent length and differed from the unscaled length.
-/

namespace OMA.S_mo_302016

open scoped Manifold ContDiff

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : Euclidean (n + 1)) 1

/-- Isometric immersion from the sphere of radius `r`, parametrized by its unit directions. -/
def IsC2IsometricImmersion (r : ℝ) (f : UnitSphere 2 → UnitSphere 4) : Prop :=
  ContMDiff (𝓡 2) (𝓡 4) 2 f ∧
    ∀ (p : UnitSphere 2) (v : TangentSpace (𝓡 2) p),
      ‖mvfderiv (𝓡 2) (fun x => (f x : Euclidean 5)) p v‖ =
        r * ‖mvfderiv (𝓡 2) (fun x : UnitSphere 2 => (x : Euclidean 3)) p v‖

theorem main :
    ∃ r : ℝ, 1 < r ∧
      ∃ f : UnitSphere 2 → UnitSphere 4,
        IsC2IsometricImmersion r f ∧ ∃ p q, p ≠ q ∧ f p = f q := by
  sorry

end OMA.S_mo_302016

