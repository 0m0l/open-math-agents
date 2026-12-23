import Mathlib

/- Source: https://mathoverflow.net/questions/221454
   Smooth extension at the collapsed end requires the angular metric to
   be round up to a positive scale and change of angular coordinates.
   After absorbing the scale in the warping function, its first
   derivative is one and all even derivatives at the tip vanish.
   The Euclidean polar radius is the radial distance because radial
   lines attain the lower length bound from the radial part of the metric. -/

namespace OMA.S_mo_221454

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Form (n : ℕ) := E n →L[ℝ] E n →L[ℝ] ℝ

def sphere (n : ℕ) : Set (E n) := Metric.sphere 0 1

def angularChange {n : ℕ} (φ ψ : E n → E n) : Prop :=
  ContDiff ℝ ⊤ φ ∧ ContDiff ℝ ⊤ ψ ∧
  Set.MapsTo φ (sphere n) (sphere n) ∧ Set.MapsTo ψ (sphere n) (sphere n) ∧
  Set.InvOn ψ φ (sphere n) (sphere n)

noncomputable def tangentPart {n : ℕ} (θ u : E n) : E n :=
  u - inner ℝ θ u • θ

noncomputable def angularPullback {n : ℕ} (g : E n → Form n)
    (φ : E n → E n) (θ u v : E n) : ℝ :=
  g (φ θ) (fderiv ℝ φ θ u) (fderiv ℝ φ θ v)

noncomputable def polarForm {n : ℕ} (f : ℝ → ℝ) (g : E n → Form n)
    (φ : E n → E n) (x u v : E n) : ℝ :=
  let θ := ‖x‖⁻¹ • x
  inner ℝ θ u * inner ℝ θ v +
    (f ‖x‖ / ‖x‖)^2 * angularPullback g φ θ (tangentPart θ u) (tangentPart θ v)

noncomputable def pathLength {n : ℕ} (G : E n → Form n) (γ : ℝ → E n) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.sqrt (G (γ s) (deriv γ s) (deriv γ s))

def hasSmoothTip {n : ℕ} (f : ℝ → ℝ) (g : E n → Form n) : Prop :=
  ∃ (φ ψ : E n → E n) (r : ℝ) (G : E n → Form n),
    angularChange φ ψ ∧ 0 < r ∧ ContDiffOn ℝ ⊤ G (Metric.ball 0 r) ∧
    (∀ x ∈ Metric.ball 0 r, (∀ u v, G x u v = G x v u) ∧
      (∀ u, u ≠ 0 → 0 < G x u u)) ∧
    (∀ x ∈ Metric.ball 0 r, x ≠ 0 → ∀ u v, G x u v = polarForm f g φ x u v) ∧
    (∀ x ∈ Metric.ball 0 r,
      IsLeast {d | ∃ γ : ℝ → E n, ContDiff ℝ 1 γ ∧ γ 0 = 0 ∧ γ 1 = x ∧
        Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 r) ∧ d = pathLength G γ} ‖x‖)

theorem main :
    ∀ (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (g : E n → Form n),
      0 < a → ContDiff ℝ ⊤ f → f 0 = 0 →
      (∀ t ∈ Set.Ioo 0 a, 0 < f t) →
      ContDiff ℝ ⊤ g →
      (∀ θ ∈ sphere n, ∀ u v, g θ u v = g θ v u) →
      (∀ θ ∈ sphere n, ∀ u, inner ℝ θ u = 0 → u ≠ 0 → 0 < g θ u u) →
      (hasSmoothTip f g ↔
        n = 0 ∨
          ∃ (φ ψ : E n → E n) (c : ℝ),
            angularChange φ ψ ∧ 0 < c ∧ c * deriv f 0 = 1 ∧
            (∀ k : ℕ, iteratedDeriv (2*k) f 0 = 0) ∧
            ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
              angularPullback g φ θ u v = c^2 * inner ℝ u v) := by
  sorry

end OMA.S_mo_221454
