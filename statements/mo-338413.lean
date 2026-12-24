import Mathlib

/-!
# Effect of the inverse exponential map on the curvature of a given curve

Source: https://mathoverflow.net/questions/338413
Credit: @pankajarm

What is stated: the question takes a curve α in a manifold, a point x close to α(t), and asks for the curvature
at s = t of the curve s ↦ exp_x⁻¹(α(s)) in the tangent space at x; the asker is satisfied with spaces of
constant curvature, works the 2-sphere as the example, and expects the result to depend only on the distance
a = d(x, α(t)) and on the angle β between α'(t) and the minimal geodesic from α(t) to x. The page has no answer.
`main` gives the closed formula on the complete simply connected surfaces of constant curvature ε / R², ε = ±1
(round sphere of radius R, hyperbolic plane of curvature -1/R²), and the flat plane. With κ the signed geodesic
curvature of α at t, sn and ct the generalized sine and cotangent of the surface evaluated at a
(R sin(a/R), cot(a/R)/R on the sphere; R sinh(a/R), coth(a/R)/R on the hyperbolic plane) and lam = a / sn the
stretch factor of the Gauss lemma that the asker found at first order, the curvature seen from x is

  lam (κ + sin β (2 cos² β / a - ct (1 + cos² β) + lam sin² β / sn)) / (cos² β + lam² sin² β)^(3/2)

(`viewedCurv`). First conjunct: sphere and hyperbolic plane together. Second conjunct: in the flat plane
exp_x⁻¹(y) = y - x and the curvature is unchanged (what the formula gives for lam = 1, sn = a, ct = 1/a).

Reading choices: surfaces only (dimension 2, the asker's worked case). The sphere is the set of p in ℝ³ with
p·p = R², the hyperbolic plane is the upper sheet of the hyperboloid p₀² + p₁² - p₂² = -R² with the metric
induced by that quadratic form; `form ε` is the ambient bilinear form for both (ε = 1 or -1). `logMap ε R x y` is
exp_x⁻¹(y), written out from exp_x(v) = cs(|v|/R) x + R sn(|v|/R) v/|v|, and `geoDist` is the geodesic distance.
`signedCurv ε ν c t` = det(ν, c', c'') / |c'|³ is the signed curvature at t of a curve c with unit normal ν: used
with ν = x/R for the curve exp_x⁻¹ ∘ α, which lies in the plane T_x (its curvature as a plane curve), and with
ν = α(t)/R for α itself (its geodesic curvature); both planes carry the orientation of the outward normal.
β is the oriented angle from α'(t) to exp_{α(t)}⁻¹(x), fixed by its cosine (the form) and its sine (a
determinant), both written in product form. Close enough is read as 0 < a, and a < π R on the sphere, i.e.
the full range where exp_x⁻¹ is defined and x ≠ α(t). α is any C² curve on the surface with α'(t) ≠ 0.

Asks left out: manifolds of dimension above 2 and of non-constant curvature; the qualitative remark that the
change of curvature should be largest when one moves perpendicularly to α'(t).
-/

namespace OMA.S_mo_338413

/-- The bilinear form `u₀ v₀ + u₁ v₁ + ε u₂ v₂` on `ℝ³` (Euclidean for `ε = 1`, Lorentzian for `ε = -1`). -/
def form (ε : ℝ) (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + ε * (u 2 * v 2)

/-- The determinant of three vectors of `ℝ³`, expanded along the first one. -/
def triple (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Generalized sine: `sin` for positive curvature, `sinh` for negative curvature. -/
noncomputable def snG (ε r : ℝ) : ℝ := if 0 < ε then Real.sin r else Real.sinh r

/-- Generalized cosine: `cos` for positive curvature, `cosh` for negative curvature. -/
noncomputable def csG (ε r : ℝ) : ℝ := if 0 < ε then Real.cos r else Real.cosh r

/-- Inverse of the generalized cosine: `arccos`, respectively `arcosh`. -/
noncomputable def arcG (ε u : ℝ) : ℝ := if 0 < ε then Real.arccos u else Real.arcosh u

/-- The model surface of curvature `ε / R²`: the sphere of radius `R` for `ε = 1`, the upper sheet of the
hyperboloid for `ε = -1`. -/
def spaceForm (ε R : ℝ) : Set (Fin 3 → ℝ) := {p | form ε p p = ε * R ^ 2 ∧ (ε = -1 → 0 < p 2)}

/-- Geodesic distance on the model surface. -/
noncomputable def geoDist (ε R : ℝ) (x y : Fin 3 → ℝ) : ℝ := R * arcG ε (ε * form ε x y / R ^ 2)

/-- The inverse exponential map `exp_x⁻¹ y`, a vector tangent at `x` of length `geoDist ε R x y`. -/
noncomputable def logMap (ε R : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (geoDist ε R x y / (R * snG ε (geoDist ε R x y / R))) • (y - csG ε (geoDist ε R x y / R) • x)

/-- Length of a tangent vector. -/
noncomputable def speed (ε : ℝ) (v : Fin 3 → ℝ) : ℝ := Real.sqrt (form ε v v)

/-- Signed curvature at `t` of the curve `c` with respect to the unit normal `ν`. -/
noncomputable def signedCurv (ε : ℝ) (ν : Fin 3 → ℝ) (c : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  triple ν (deriv c t) (deriv (deriv c) t) / speed ε (deriv c t) ^ 3

/-- The curvature seen from `x`, in terms of the generalized sine `sn` and cotangent `ct` at the distance
`a`, the angle `β` and the curvature `κ` of the curve itself. -/
noncomputable def viewedCurv (sn ct a β κ : ℝ) : ℝ :=
  (a / sn) * (κ + Real.sin β *
      (2 * Real.cos β ^ 2 / a - ct * (1 + Real.cos β ^ 2) + (a / sn) * Real.sin β ^ 2 / sn)) /
    Real.sqrt (Real.cos β ^ 2 + (a / sn) ^ 2 * Real.sin β ^ 2) ^ 3

/-- Signed curvature at `t` of a curve in the plane `ℝ²`. -/
noncomputable def planeCurv (c : ℝ → Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (deriv c t 0 * deriv (deriv c) t 1 - deriv c t 1 * deriv (deriv c) t 0) /
    Real.sqrt (deriv c t 0 ^ 2 + deriv c t 1 ^ 2) ^ 3

theorem main :
    (∀ (ε R : ℝ) (α : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t β : ℝ),
      (ε = 1 ∨ ε = -1) → 0 < R → ContDiff ℝ 2 α →
      (∀ s, α s ∈ spaceForm ε R) → x ∈ spaceForm ε R → deriv α t ≠ 0 →
      0 < geoDist ε R x (α t) → (ε = 1 → geoDist ε R x (α t) < Real.pi * R) →
      form ε (logMap ε R (α t) x) (deriv α t) =
        geoDist ε R x (α t) * speed ε (deriv α t) * Real.cos β →
      triple ((1 / R) • α t) (deriv α t) (logMap ε R (α t) x) =
        geoDist ε R x (α t) * speed ε (deriv α t) * Real.sin β →
      signedCurv ε ((1 / R) • x) (fun s => logMap ε R x (α s)) t =
        viewedCurv (R * snG ε (geoDist ε R x (α t) / R))
          (csG ε (geoDist ε R x (α t) / R) / (R * snG ε (geoDist ε R x (α t) / R)))
          (geoDist ε R x (α t)) β (signedCurv ε ((1 / R) • α t) α t)) ∧
    (∀ (α : ℝ → Fin 2 → ℝ) (x : Fin 2 → ℝ) (t : ℝ),
      planeCurv (fun s => α s - x) t = planeCurv α t) := by
  sorry

end OMA.S_mo_338413
