import Mathlib

/-!
# Weakly geodesible vector fields on the punctured plane

Source: https://mathoverflow.net/questions/323126
Credit: @dzako

Let $X$ be a smooth nonvanishing vector field on the punctured plane $M = \mathbb{R}^2 \setminus \{0\}$
equipped with a smooth Riemannian metric $g = E\,dx^2 + 2F\,dx\,dy + G\,dy^2$. For each $p \in M$,
let $\kappa_g(p)$ denote the signed geodesic curvature of the orbit of $X$ through $p$ and
$|X(p)|_g = \sqrt{g_p(X(p), X(p))}$. We say that $X$ has the weak geodesibility (WG) property with
metric $g$ if there exists a smooth function $u \in C^\infty(M)$ such that
$$X \cdot u = du(X) = \kappa_g |X|_g$$
everywhere on $M$, and that $X$ is WG if such a Riemannian metric $g$ exists.

We formalize all three questions from the post:
1. Is the Van der Pol vector field
   $$(V)\qquad x' = y - (x^3 - x), \qquad y' = -x$$
   a WG vector field on $\mathbb{R}^2 \setminus \{0\}$?
2. Does there exist a negatively curved (respectively, positively curved) Riemannian metric $g$ on
   $\mathbb{R}^2 \setminus \{0\}$ for which $\kappa_g |V|_g$ lies in the range of the derivation $V$?
3. Does the degree-5 non-geodesible polynomial vector field from MO #274981,
   $$x' = x(1 - x^2 - y^2)(x^2 + y^2 - 3) - y(2 - x^2 - y^2),$$
   $$y' = y(1 - x^2 - y^2)(x^2 + y^2 - 3) + x(2 - x^2 - y^2),$$
   generate a WG flow on $\mathbb{R}^2 \setminus \{0\}$?
-/

namespace OMA.S_mo_323126

open Set

/-- The punctured plane $\mathbb{R}^2 \setminus \{0\}$. -/
def puncturedPlane : Set (ℝ × ℝ) := ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))ᶜ

/-- Partial derivative with respect to the first coordinate $x$. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (1, 0)

/-- Partial derivative with respect to the second coordinate $y$. -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (0, 1)

/-- Indexed partial derivative $\partial_i f$ for $i \in \mathrm{Fin}\,2$. -/
noncomputable def partialDir (i : Fin 2) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if i = 0 then partialX f p else partialY f p

/-- A smooth Riemannian metric $g = E\,dx^2 + 2F\,dx\,dy + G\,dy^2$ on $\mathbb{R}^2 \setminus \{0\}$. -/
structure Metric2D where
  E : ℝ × ℝ → ℝ
  F : ℝ × ℝ → ℝ
  G : ℝ × ℝ → ℝ
  smooth_E : ContDiffOn ℝ (⊤ : ℕ∞) E puncturedPlane
  smooth_F : ContDiffOn ℝ (⊤ : ℕ∞) F puncturedPlane
  smooth_G : ContDiffOn ℝ (⊤ : ℕ∞) G puncturedPlane
  pos_E : ∀ p ∈ puncturedPlane, 0 < E p
  pos_det : ∀ p ∈ puncturedPlane, 0 < E p * G p - (F p) ^ 2

/-- Metric component $g_{ij}$. -/
def Metric2D.comp (g : Metric2D) (i j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  if i = 0 then (if j = 0 then g.E p else g.F p)
  else (if j = 0 then g.F p else g.G p)

/-- Determinant $\det g = E G - F^2$. -/
def Metric2D.det (g : Metric2D) (p : ℝ × ℝ) : ℝ :=
  g.E p * g.G p - (g.F p) ^ 2

/-- Inverse metric component $g^{ij}$. -/
noncomputable def Metric2D.invComp (g : Metric2D) (i j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  if i = 0 then (if j = 0 then g.G p / g.det p else -g.F p / g.det p)
  else (if j = 0 then -g.F p / g.det p else g.E p / g.det p)

/-- Levi-Civita Christoffel symbols $\Gamma^k_{ij}$ of `g`. -/
noncomputable def christoffel (g : Metric2D) (k i j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 2, g.invComp k l p *
    (partialDir i (g.comp j l) p + partialDir j (g.comp i l) p - partialDir l (g.comp i j) p)

/-- Riemann curvature tensor component $R^k_{\ell i j}$ of `g`. -/
noncomputable def riemann (g : Metric2D) (k l i j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  partialDir i (christoffel g k j l) p - partialDir j (christoffel g k i l) p +
    ∑ m : Fin 2, (christoffel g k i m p * christoffel g m j l p -
      christoffel g k j m p * christoffel g m i l p)

/-- Gaussian curvature $K_g = R_{0101} / \det g$ of `g`. -/
noncomputable def gaussianCurvature (g : Metric2D) (p : ℝ × ℝ) : ℝ :=
  (g.E p * riemann g 0 1 0 1 p + g.F p * riemann g 1 1 0 1 p) / g.det p

/-- Signed geodesic curvature times speed $\kappa_g(p) \cdot |X(p)|_g$ of the integral curve of $X$
through $p$ with respect to the positively oriented $g$-orthonormal frame $(T, N)$ along $X$. -/
noncomputable def geodesicCurvSpeed (g : Metric2D) (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  let P := (X p).1
  let Q := (X p).2
  let Px := partialX (fun q => (X q).1) p
  let Py := partialY (fun q => (X q).1) p
  let Qx := partialX (fun q => (X q).2) p
  let Qy := partialY (fun q => (X q).2) p
  let A0 := P * Px + Q * Py +
    christoffel g 0 0 0 p * P ^ 2 + 2 * christoffel g 0 0 1 p * P * Q + christoffel g 0 1 1 p * Q ^ 2
  let A1 := P * Qx + Q * Qy +
    christoffel g 1 0 0 p * P ^ 2 + 2 * christoffel g 1 0 1 p * P * Q + christoffel g 1 1 1 p * Q ^ 2
  Real.sqrt (g.det p) / (g.E p * P ^ 2 + 2 * g.F p * P * Q + g.G p * Q ^ 2) * (P * A1 - Q * A0)

/-- Directional derivative $X \cdot u = du(X)$. -/
noncomputable def vecDeriv (X : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (X p).1 * partialX u p + (X p).2 * partialY u p

/-- `X` satisfies the WG property on $\mathbb{R}^2 \setminus \{0\}$ with respect to `g`. -/
def IsWGWithMetric (X : ℝ × ℝ → ℝ × ℝ) (g : Metric2D) : Prop :=
  ∃ u : ℝ × ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u puncturedPlane ∧
    ∀ p ∈ puncturedPlane, vecDeriv X u p = geodesicCurvSpeed g X p

/-- `X` is a weakly geodesible (WG) vector field on $\mathbb{R}^2 \setminus \{0\}$. -/
def IsWG (X : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ g : Metric2D, IsWGWithMetric X g

/-- The Van der Pol vector field $x' = y - (x^3 - x)$, $y' = -x$. -/
def vanDerPol (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 - (p.1 ^ 3 - p.1), -p.1)

/-- The degree-5 non-geodesible polynomial vector field from MO #274981. -/
def nonGeodesibleDeg5 (p : ℝ × ℝ) : ℝ × ℝ :=
  let r2 := p.1 ^ 2 + p.2 ^ 2
  (p.1 * (1 - r2) * (r2 - 3) - p.2 * (2 - r2),
   p.2 * (1 - r2) * (r2 - 3) + p.1 * (2 - r2))

/-- All three questions of MO 323126 have affirmative answers:
(1) the Van der Pol vector field is WG on $\mathbb{R}^2 \setminus \{0\}$;
(2) there exist both a strictly negatively curved metric and a strictly positively curved metric on
$\mathbb{R}^2 \setminus \{0\}$ realizing the WG property for Van der Pol;
(3) the degree-5 non-geodesible system from MO #274981 is WG on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem main :
    IsWG vanDerPol ∧
    (∃ g : Metric2D, (∀ p ∈ puncturedPlane, gaussianCurvature g p < 0) ∧
      IsWGWithMetric vanDerPol g) ∧
    (∃ g : Metric2D, (∀ p ∈ puncturedPlane, 0 < gaussianCurvature g p) ∧
      IsWGWithMetric vanDerPol g) ∧
    IsWG nonGeodesibleDeg5 := by
  sorry

end OMA.S_mo_323126
