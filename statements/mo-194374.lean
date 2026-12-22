import Mathlib

/-!
# Covariant closedness does not imply invariance under horizontal flow

Source: https://mathoverflow.net/questions/194374

This is the final explicit question of the post. We take the smooth principal
circle bundle given by projection from the product of two circles, with right
rotation in the fiber. The circle acts trivially on its real angular Lie
algebra. Below the angular coordinates are smooth local charts, so exterior
differentiation in those coordinates computes exterior differentiation of
the global forms. For the basic form, ordinary closedness implies covariant
closedness as in the source. Differentiating the pulled-back form along the
horizontal flow at time zero computes its Lie derivative.
-/

open scoped Manifold ContDiff
open Function

namespace OMA.S_mo_194374

noncomputable section

abbrev Torus := Circle × Circle

abbrev R2 := ℝ × ℝ

abbrev I2 := (𝓡 1).prod (𝓡 1)

abbrev RModel := 𝓘(ℝ, R2)

def projection : Torus → Circle := Prod.fst

def rightAction (g : Circle) (p : Torus) : Torus := (p.1, p.2 * g)

def coordinates : R2 → Torus := Prod.map Circle.exp Circle.exp

def flow (s : ℝ) (p : Torus) : Torus :=
  (p.1 * Circle.exp s, p.2 * Circle.exp (s / 2))

def horizontal (u : ℝ) : R2 := (u, u / 2)

def horizontalProjection : R2 →L[ℝ] R2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1/2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)

abbrev Form1 := R2 [⋀^Fin 1]→L[ℝ] ℝ

def intoComplex (z : Circle) : ℂ := z.val

def angular (z : Circle) : TangentSpace (𝓡 1) z →L[ℝ] ℝ :=
  (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (star (z : ℂ)))).comp
    (mvfderiv (𝓡 1) intoComplex z)

abbrev TorusForm (p : Torus) := TangentSpace I2 p [⋀^Fin 1]→L[ℝ] ℝ

def connection (p : Torus) : TorusForm p :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0
    ((angular p.2).comp (ContinuousLinearMap.snd ℝ _ _) -
      (1/2 : ℝ) • (angular p.1).comp (ContinuousLinearMap.fst ℝ _ _))

def beta (p : Torus) : TorusForm p :=
  (2 + (intoComplex p.1).im) • ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0
    ((angular p.1).comp (ContinuousLinearMap.fst ℝ _ _))

def angularPullback (form : (p : Torus) → TorusForm p) (x : R2) : Form1 :=
  (form (coordinates x)).compContinuousLinearMap (mfderiv RModel I2 coordinates x)

def covariantExterior (form : (p : Torus) → TorusForm p) (x : R2) : R2 [⋀^Fin 2]→L[ℝ] ℝ :=
  (extDeriv (angularPullback form) x).compContinuousLinearMap horizontalProjection

def flowedPullback (s : ℝ) (form : (p : Torus) → TorusForm p) (x : R2) : Form1 :=
  (form (flow s (coordinates x))).compContinuousLinearMap
    (mfderiv RModel I2 (flow s ∘ coordinates) x)

def baseBeta (z : Circle) : TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] ℝ :=
  (2 + (intoComplex z).im) • ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0 (angular z)

def localAngle (t : ℝ) (z : Circle) : ℝ := t + (intoComplex ((Circle.exp t)⁻¹ * z)).arg

def angleCoordinates (x : R2) (p : Torus) : R2 :=
  (localAngle x.1 p.1, localAngle x.2 p.2)

/-- A compact example with a flat connection and nontrivial holonomy. The basic
one-form is closed, yet its Lie derivative evaluates to one on a horizontal
vector. Normalization is evaluated on the actual derivative of the fiber orbit. -/
theorem main :
    (CompactSpace Circle ∧ CompactSpace Torus ∧
      (∀ p : Torus, rightAction 1 p = p) ∧
      (∀ p : Torus, ∀ a b : Circle, rightAction b (rightAction a p) = rightAction (a * b) p) ∧
      (∀ p q : Torus, projection p = projection q → ∃! g, rightAction g p = q)) ∧
    ContMDiff ((𝓡 1).prod I2) I2 ∞ (fun q : Circle × Torus => rightAction q.1 q.2) ∧
    Surjective coordinates ∧ ContMDiff RModel I2 ∞ coordinates ∧
    (∀ x : R2, ContMDiffAt I2 RModel ∞ (angleCoordinates x) (coordinates x) ∧
      (angleCoordinates x ∘ coordinates =ᶠ[nhds x] id) ∧
      (∀ p : Torus, coordinates (angleCoordinates x p) = p)) ∧
    (∀ g z : Circle, g * z * g⁻¹ = z) ∧
    (∀ (x : R2) (u : ℝ), (connection (coordinates x)) (fun _ =>
      mfderiv 𝓘(ℝ, ℝ) I2 (fun s : ℝ => rightAction (Circle.exp (s * u)) (coordinates x)) 0 1)
      = u) ∧
    (∀ (g : Circle) (x : R2),
      (connection (rightAction g (coordinates x))).compContinuousLinearMap
        (mfderiv RModel I2 (rightAction g ∘ coordinates) x) = angularPullback connection x) ∧
    ContDiff ℝ ∞ (angularPullback connection) ∧
    extDeriv (angularPullback connection) = 0 ∧
    (∀ s : ℝ, ContMDiff I2 I2 ∞ (flow s)) ∧
    (∀ (s : ℝ) (x : R2), flow s (coordinates x) = coordinates (x + horizontal s)) ∧
    (∀ (x : R2) (u : ℝ), angularPullback connection x (fun _ => horizontal u) = 0) ∧
    (∀ (x v : R2), horizontalProjection v = horizontal v.1 ∧
      v - horizontalProjection v = (0, angularPullback connection x (fun _ => v))) ∧
    (projection (flow (2 * Real.pi) (1, 1)) = 1 ∧ flow (2 * Real.pi) (1, 1) ≠ (1, 1)) ∧
    (∀ p : Torus, beta p =
      (baseBeta (projection p)).compContinuousLinearMap (mfderiv I2 (𝓡 1) projection p)) ∧
    ContDiff ℝ ∞ (angularPullback beta) ∧
    extDeriv (angularPullback beta) = 0 ∧
    covariantExterior beta = 0 ∧
    HasDerivAt (fun s : ℝ => flowedPullback s beta 0 (fun _ => horizontal 1)) 1 0 := by
  sorry

end
end OMA.S_mo_194374
