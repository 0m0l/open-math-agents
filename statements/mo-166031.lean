import Mathlib

/-!
# Uniform derivative bounds for exponential pullbacks on round spheres

Source: https://mathoverflow.net/questions/166031

The question explicitly asks whether all the exponents βₖ can be zero under
nonflat curvature assumptions. The unit round spheres provide such examples.
The estimate is uniform in the base point, the entire tangent space, and the
smooth scalar function. Its Cᵏ norm uses derivatives of the canonical radial
extension along the sphere. The same induced metric has a two-plane of
sectional curvature one on the round two-sphere.
-/

open Set Metric
open scoped ContDiff Manifold RealInnerProductSpace Classical

namespace OMA.S_mo_166031

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

noncomputable def radialExtension (f : UnitSphere E → ℝ) (v : E) : ℝ :=
  if h : v = 0 then 0 else f ⟨‖v‖⁻¹ • v, by
    have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hv]⟩

noncomputable def radialCNorm (k : ℕ) (f : UnitSphere E → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), sSup ((fun x : E ↦
      ‖iteratedFDerivWithin ℝ j (radialExtension f) ({0}ᶜ : Set E) x‖) ''
    Metric.sphere (0 : E) 1)

noncomputable abbrev RoundTangent (p : UnitSphere E) := (ℝ ∙ (p : E))ᗮ

noncomputable def roundCurve (p v : E) (t : ℝ) : E :=
  Real.cos (t * ‖v‖) • p + (Real.sin (t * ‖v‖) / ‖v‖) • v

/-- The ambient orthogonal tangent projection along the unit sphere. -/
noncomputable def tangentProjection (p w : E) : E := w - inner ℝ p w • p

/-- Geodesic equation for the metric induced by the ambient inner product.
The induced connection differentiates the velocity and projects to the tangent space. -/
def IsRoundGeodesic (c u : ℝ → E) : Prop :=
  (∀ t, ‖c t‖ = 1) ∧ (∀ t, HasDerivAt c (u t) t) ∧
    (∀ t, HasDerivAt u (deriv u t) t) ∧
    (∀ t, tangentProjection (c t) (deriv u t) = 0)

/-- The round covariant derivative in the direction of a tangent vector.
An ambient representation of the field is differentiated along the geodesic
with that initial velocity, and the derivative is projected to the tangent space. -/
noncomputable def roundCovariantDerivative (p u : E) (F : E → E) : E :=
  tangentProjection p (deriv (fun t ↦ F (roundCurve p u t)) 0)

/-- Ambient formula for the derivative of the field obtained by projecting b
in the direction of the field obtained by projecting a. -/
noncomputable def covariantProjectField (a b p : E) : E :=
  (-inner ℝ p b) • tangentProjection p a

/-- Bracket at p of the two tangent vector fields obtained by projecting a and b.
Both directional derivatives are taken in the ambient space, where their
difference is the pushforward of the Lie bracket of the tangent fields. -/
noncomputable def roundProjectFieldBracket (p a b : E) : E :=
  deriv (fun t ↦ tangentProjection (roundCurve p (tangentProjection p a) t) b) 0 -
  deriv (fun t ↦ tangentProjection (roundCurve p (tangentProjection p b) t) a) 0

/-- Curvature of the induced tangent projection connection, evaluated using
the local tangent fields obtained by projecting the three given vectors. -/
noncomputable def roundCurvatureAt (p a b c : E) : E :=
  roundCovariantDerivative p (tangentProjection p a) (covariantProjectField b c) -
  roundCovariantDerivative p (tangentProjection p b) (covariantProjectField a c) -
  roundCovariantDerivative p (roundProjectFieldBracket p a b) (fun q ↦ tangentProjection q c)

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- A nonflat example in which the original derivative estimates have βₖ = 0
at every order, with the exponential characterized by its initial-value problem. -/
theorem main :
    (∃ p a b : Ambient 2,
      p ∈ Metric.sphere (0 : Ambient 2) 1 ∧
      inner ℝ p a = 0 ∧ inner ℝ p b = 0 ∧
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℝ a b = 0 ∧
      inner ℝ (roundCurvatureAt p a b b) a = 1) ∧
    ∀ d : ℕ,
      IsCompact (Metric.sphere (0 : Ambient d) 1) ∧
      (∀ p : UnitSphere (Ambient d),
        ∃ e : TangentSpace (𝓡 d) p ≃L[ℝ] RoundTangent p,
          ∀ w, (e w : Ambient d) =
            mvfderiv (𝓡 d) (Subtype.val : UnitSphere (Ambient d) → Ambient d) p w) ∧
      ∃ exp : (p : UnitSphere (Ambient d)) → RoundTangent p → UnitSphere (Ambient d),
        (∀ (p : UnitSphere (Ambient d)) (v : RoundTangent p),
          ∃ c u : ℝ → Ambient d, IsRoundGeodesic c u ∧ c 0 = (p : Ambient d) ∧
          u 0 = (v : Ambient d) ∧
          (∀ c' u' : ℝ → Ambient d, IsRoundGeodesic c' u' →
            c' 0 = (p : Ambient d) → u' 0 = (v : Ambient d) → c' = c) ∧
          c 1 = (exp p v : Ambient d)) ∧
        ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : UnitSphere (Ambient d)) (f : UnitSphere (Ambient d) → ℝ),
          ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f → ∀ v : RoundTangent p,
            ‖iteratedFDeriv ℝ k (f ∘ exp p) v‖ ≤ A * radialCNorm k f := by
  sorry

end OMA.S_mo_166031
