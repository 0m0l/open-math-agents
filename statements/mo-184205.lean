import Mathlib

/-!
# The tension field is not exactly a normalized spherical average of `exp⁻¹`
Source: https://mathoverflow.net/questions/184205

The asker asks whether, for a smooth map `f : M → N` of Riemannian manifolds, the tension field satisfies the exact
identity `τ(f)_x = C_r ∫_{Σ_r} exp_{f(x)}⁻¹ (f(y)) dσ(y)` for every small radius `r`, with a constant `C_r`
depending only on `r` (and `dσ` the induced volume element of the geodesic sphere `Σ_r`, or the push-forward of the
volume element of `S_r ⊂ T_x M`), and suspects it may only hold approximately for small `r`.

Answer: the exact identity is false, already for the flat model `M = ℝᵐ` (Euclidean metric, any `m ≥ 1`) and
`N = ℝ`. There `τ(f) = Δf`, `exp_{f(x)}⁻¹ (f(y)) = f(y) - f(x)`, `Σ_r` is the round sphere of radius `r` about `x`,
and both choices of `dσ` coincide with `r^(m-1)` times the image of the standard surface measure of the unit sphere
`S^(m-1)` under `u ↦ x + r u` (Mathlib's `Measure.toSphere` of Lebesgue measure). The factor `r^(m-1)` can be absorbed
into `C_r`, so the asker's identity at `x = 0` reads `Δ f 0 = C ∫_{S^(m-1)} (f (r u) - f 0) dσ(u)`. We prove that for
every `m ≥ 1` and every radius `r > 0` there is NO constant `C` for which this holds for all smooth `f`. (Test
functions `‖y‖⁴`, whose Laplacian vanishes at `0` while its spherical average does not, and `‖y‖²`.) So the tension
field is only the limit `r → 0` of such normalized averages, not equal to them.
-/

namespace OMA.S_mo_184205

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

theorem main : ∀ (m : ℕ), 0 < m → ∀ r : ℝ, 0 < r → ¬ ∃ C : ℝ,
    ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ f →
      Δ f 0 = C * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        (f (r • (u : EuclideanSpace ℝ (Fin m))) - f 0)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere) := by
  sorry

end OMA.S_mo_184205
