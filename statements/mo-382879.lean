import Mathlib

/-!
# Blowing up the zero section of the geodesic vector field (MathOverflow 382879)

Source: https://mathoverflow.net/questions/382879

The question: for a Riemannian manifold `M`, the geodesic vector field on `TM` vanishes exactly on
the zero section (a non-isolated singular set). Perform the blow-up of this whole singular
manifold, as is done for curves of singularities in the study of canard cycles (Dumortier and
Roussarie, polar blow-up of the singular set followed by division by the radial variable), and
determine the resulting dynamics and geometric consequences.

Reading used here. The geodesic vector field, its zero section and the fibrewise polar blow-up are
all local over the base: every Riemannian manifold is covered by charts `U ⊆ ℝ^n` over which
`TM = U × ℝ^n` and the metric is a smooth field `g` of symmetric positive definite matrices. We
therefore work over an arbitrary open set `U ⊆ ℝ^n` with an arbitrary smooth Riemannian metric `g`,
which is exactly the chart-wise content of the question for every Riemannian manifold.

* Geodesic vector field on `TU = U × ℝ^n`: `X(x, v) = (v, -Γ_x(v, v))`, where `Γ` are the
  Christoffel symbols of the Levi-Civita connection; integral curves are `(c, c')`, `c` a geodesic.
* Blow-up of the zero section: the blown-up space is `SU × [0, ∞)`, where
  `SU = {(x, θ) : g_x(θ, θ) = 1}` is the unit sphere bundle, with blow-down map
  `Φ((x, θ), r) = (x, r θ)`; the exceptional divisor is `SU × {0}`.
* Blown-up (desingularized) vector field `Y = Φ^* X / r`: we show that `Y((x, θ), r) = (X(x, θ), 0)`.

The answer proved (`main`):
1. the singular set of `X` over `U` is exactly the zero section;
2. `Φ` is a bijection from `SU × (0, ∞)` onto the complement of the zero section and collapses the
   exceptional divisor `SU × {0}` onto the zero section (onto it when `n > 0`);
3. `r • DΦ(Y) = X ∘ Φ` on the blown-up space, so `Y` is the pull-back of `X` divided by `r`;
4. `Y` is tangent to the blown-up space (it preserves `g_x(θ, θ)`, which is the conservation of
   energy for geodesics) and has zero `r`-component;
5. `Y` has no zeros at all: a single blow-up removes the singularity completely; no singular points
   (hence no slow-fast or canard phenomena) appear on the exceptional divisor;
6. geometric consequences for integral curves: the levels `SU × {r}` (in particular the exceptional
   divisor) are invariant, the blown-up flow is the unit-speed geodesic flow of `SU` on every level,
   and the blow-down of an integral curve on the level `r`, with time rescaled by `r`, is an integral
   curve of `X`, that is, a geodesic of speed `r`.
-/

namespace OMA.S_mo_382879

open Set Matrix

/-- Coordinates in a chart: `ℝ^n`. -/
abbrev Coord (n : ℕ) := Fin n → ℝ

/-- Partial derivative `∂_k g_{ij}` of the metric coefficients at `x`. -/
noncomputable def metricDeriv {n : ℕ} (g : Coord n → Matrix (Fin n) (Fin n) ℝ) (x : Coord n)
    (k i j : Fin n) : ℝ :=
  fderiv ℝ (fun y => g y i j) x (Pi.single k 1)

/-- Christoffel symbols of the second kind of the Levi-Civita connection:
`Γ^i_{jk} = (1/2) g^{il} (∂_j g_{lk} + ∂_k g_{lj} - ∂_l g_{jk})`. -/
noncomputable def christoffel {n : ℕ} (g : Coord n → Matrix (Fin n) (Fin n) ℝ) (x : Coord n)
    (i j k : Fin n) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ i l *
    (metricDeriv g x j l k + metricDeriv g x k l j - metricDeriv g x l j k)

/-- The geodesic vector field (geodesic spray) on `TU = U × ℝ^n`: `(x, v) ↦ (v, -Γ_x(v, v))`. -/
noncomputable def geodesicField {n : ℕ} (g : Coord n → Matrix (Fin n) (Fin n) ℝ)
    (p : Coord n × Coord n) : Coord n × Coord n :=
  (p.2, fun i => -∑ j, ∑ k, christoffel g p.1 i j k * p.2 j * p.2 k)

/-- Squared length `g_x(v, v)` of the tangent vector `p = (x, v)`. -/
def sqNorm {n : ℕ} (g : Coord n → Matrix (Fin n) (Fin n) ℝ) (p : Coord n × Coord n) : ℝ :=
  p.2 ⬝ᵥ (g p.1 *ᵥ p.2)

/-- The unit sphere bundle `SU` of `(U, g)`. -/
def unitSphereBundle {n : ℕ} (U : Set (Coord n)) (g : Coord n → Matrix (Fin n) (Fin n) ℝ) :
    Set (Coord n × Coord n) :=
  {p | p.1 ∈ U ∧ sqNorm g p = 1}

/-- The blown-up space `SU × [0, ∞)`; its exceptional divisor is `SU × {0}`. -/
def blowUpSpace {n : ℕ} (U : Set (Coord n)) (g : Coord n → Matrix (Fin n) (Fin n) ℝ) :
    Set ((Coord n × Coord n) × ℝ) :=
  unitSphereBundle U g ×ˢ Ici 0

/-- The blow-down map (polar coordinates in the fibres): `((x, θ), r) ↦ (x, r θ)`. -/
def blowDown {n : ℕ} (q : (Coord n × Coord n) × ℝ) : Coord n × Coord n :=
  (q.1.1, q.2 • q.1.2)

/-- The blown-up vector field `((x, θ), r) ↦ (X(x, θ), 0)`; `main` shows it is `Φ^* X / r`. -/
noncomputable def blownUpField {n : ℕ} (g : Coord n → Matrix (Fin n) (Fin n) ℝ)
    (q : (Coord n × Coord n) × ℝ) : (Coord n × Coord n) × ℝ :=
  (geodesicField g q.1, 0)

theorem main :
    ∀ (n : ℕ) (U : Set (Coord n)) (g : Coord n → Matrix (Fin n) (Fin n) ℝ),
      IsOpen U →
      (∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => g x i j) U) →
      (∀ x ∈ U, (g x).PosDef) →
      -- (1) the singular set of the geodesic field over `U` is exactly the zero section
      (∀ x ∈ U, ∀ v : Coord n, geodesicField g (x, v) = 0 ↔ v = 0) ∧
      -- (2) `blowDown` is the polar blow-up of the zero section
      BijOn blowDown (unitSphereBundle U g ×ˢ Ioi 0) {p | p.1 ∈ U ∧ p.2 ≠ 0} ∧
      MapsTo blowDown (unitSphereBundle U g ×ˢ {0}) (U ×ˢ {0}) ∧
      (0 < n → SurjOn blowDown (unitSphereBundle U g ×ˢ {0}) (U ×ˢ {0})) ∧
      -- (3) the blown-up field is the pull-back of the geodesic field divided by `r`
      (∀ q ∈ blowUpSpace U g,
        q.2 • fderiv ℝ blowDown q (blownUpField g q) = geodesicField g (blowDown q)) ∧
      -- (4) it is tangent to the blown-up space: it preserves `g_x(θ, θ)` and `r`
      (∀ q ∈ blowUpSpace U g,
        fderiv ℝ (sqNorm g) q.1 (blownUpField g q).1 = 0 ∧ (blownUpField g q).2 = 0) ∧
      -- (5) it has no zeros: the blow-up removes the singular set completely
      (∀ q ∈ blowUpSpace U g, blownUpField g q ≠ 0) ∧
      -- (6) integral curves: the levels `SU × {r}` (the divisor for `r = 0`) are invariant, the
      -- flow on them is the unit-speed geodesic flow, and blowing down with time rescaled by `r`
      -- gives the geodesics of speed `r`
      (∀ (a b : ℝ) (γ : ℝ → (Coord n × Coord n) × ℝ),
        (∀ t ∈ Ioo a b, (γ t).1.1 ∈ U ∧ HasDerivAt γ (blownUpField g (γ t)) t) →
        ∀ t₀ ∈ Ioo a b, γ t₀ ∈ blowUpSpace U g →
          (∀ t ∈ Ioo a b, γ t ∈ blowUpSpace U g ∧ (γ t).2 = (γ t₀).2 ∧
              HasDerivAt (fun t => (γ t).1) (geodesicField g (γ t).1) t) ∧
          (∀ s : ℝ, (γ t₀).2 * s ∈ Ioo a b →
              HasDerivAt (fun s => blowDown (γ ((γ t₀).2 * s)))
                (geodesicField g (blowDown (γ ((γ t₀).2 * s)))) s)) := by
  sorry

end OMA.S_mo_382879
