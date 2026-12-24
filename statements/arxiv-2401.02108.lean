import Mathlib

/-!
# Scaling, Eigenpair Rescaling, Integral Elimination, and Linear Stability for Hele-Shaw Flows

Source: https://arxiv.org/abs/2401.02108
Claims formalized:
- Section 2.2 (`Linear analysis`, equation `(linear)`): for a radial Hele-Shaw interface
  with radius `R(t) > 0`, flux `R(t) R'(t) = J(t)`, azimuthal mode `k > 2`,
  `C_k = k(k^2 - 1)/(k - 2)`, and shape factor `f(t) = δ(t)/R(t)` obeying
  `f'(t) = ((k - 2)/R(t)^2) (J(t) - C_k/R(t)) f(t)`:
  when `f(t) > 0`, `f'(t) > 0 ↔ J(t) > C_k/R(t)` and `f'(t) < 0 ↔ J(t) < C_k/R(t)`;
  when `J(t) = C_k/R(t)` on `[t₀, t₁]`, `f` is constant on `[t₀, t₁]`;
  and for constant flux `J`, `R(t)^2 = R(0)^2 + 2 J t`.
- Section 3 (`Nonlinear theory`, equations `(mu1)`, `(mu2)`, `(velocity)`, `(solu)`):
  exact algebraic elimination of single- and double-layer densities `γ₁, γ₂` from
  the Young-Laplace jump `P₁ - P₂ = τ κ` and velocity continuity
  `∂_n P₁ = -V/K₁`, `∂_n P₂ = -V/K₂` (`K₁, K₂ ≠ 0`).
- Section 3 (`eq:MO`, `eq:selfG`, `eq:fluxc`, `eq:fluxc2` and scaling property):
  for a `C²` curve `γ : ℝ → ℝ × ℝ` parameterized on `[a, b]` with nonzero speed,
  nonzero distance to the origin, the 2D Green's function normal derivatives `greenD1`,
  `greenD2`, curvature `curv`, outward normal `outNormal`, shoelace area `area`,
  and the exact double-layer constant-potential vanishing condition
  `∫ s in a..b, greenD2 (γ t) (γ s) (n t) (n s) * speed s = 0` (plus interval
  integrability of the `ln |γ|` and `greenD2` kernels):
  for every `β > 0`, `opM τ (scaleCurve β γ) a b t = β^(-2) * opM τ γ a b t` and
  `opG K₁ K₂ (scaleCurve β γ) a b t = β * opG K₁ K₂ γ a b t`.
  Consequently, if `(γ, C)` is an eigenpair (`opM + C * opG = 0`), then
  `(scaleCurve β γ, C / β^3)` is also an eigenpair; for any `C > 0, C₀ > 0`,
  `β = (C / C₀)^(1/3)` rescales to eigenvalue `C₀`; and `R'(t) R(t)^2 = C` implies
  `R(t)^3 = R(0)^3 + 3 C t`.

Conventions mapped to Mathlib:
- Planar vectors are `ℝ × ℝ`; curves are `γ : ℝ → ℝ × ℝ`.
- `deriv` denotes differentiation along `ℝ`; `∫ s in a..b, ...` is `intervalIntegral`.
- Note on `opG`: the paper assumes `∫_Γ ∂²G/(∂n ∂n') ds = 0` implicitly when stating
  `G[β x] = β G[x]`; we state this cancellation hypothesis explicitly for the given `t`
  together with `IntervalIntegrable` on the two kernel terms and `∀ s ∈ Set.uIcc a b,
  0 < normSq2 (γ s)`.

Not stated:
- The quasi-Newton numerical scheme (Section 4) and numerical self-similar shapes
  (Section 5), as well as the singular-integral evaluation of `∫ ∂²G/(∂n ∂n') ds = 0`
  and the existence of noncircular eigenpairs, are not stated.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2401_02108

def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2
def cross2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
def normSq2 (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2

noncomputable def greenD1 (x y nx : ℝ × ℝ) : ℝ :=
  let z : ℝ × ℝ := (x.1 - y.1, x.2 - y.2)
  dot2 z nx / (2 * Real.pi * normSq2 z)

noncomputable def greenD2 (x y nx ny : ℝ × ℝ) : ℝ :=
  let z : ℝ × ℝ := (x.1 - y.1, x.2 - y.2)
  (-dot2 nx ny * normSq2 z + 2 * dot2 z nx * dot2 z ny) / (2 * Real.pi * normSq2 z ^ 2)

def scaleCurve (β : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (β * (γ t).1, β * (γ t).2)

noncomputable def vel (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (deriv (fun s => (γ s).1) t, deriv (fun s => (γ s).2) t)

noncomputable def acc (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (deriv (fun s => (vel γ s).1) t, deriv (fun s => (vel γ s).2) t)

noncomputable def speed (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (normSq2 (vel γ t))

noncomputable def outNormal (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((vel γ t).2 / speed γ t, -(vel γ t).1 / speed γ t)

noncomputable def curv (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  cross2 (vel γ t) (acc γ t) / speed γ t ^ 3

noncomputable def area (γ : ℝ → ℝ × ℝ) (a b : ℝ) : ℝ :=
  (1 / 2) * ∫ t in a..b, cross2 (γ t) (vel γ t)

noncomputable def opM (τ : ℝ) (γ : ℝ → ℝ × ℝ) (a b t : ℝ) : ℝ :=
  ∫ s in a..b, τ * curv γ s * greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s

noncomputable def opG (K₁ K₂ : ℝ) (γ : ℝ → ℝ × ℝ) (a b t : ℝ) : ℝ :=
  (1 / 2) * ((K₁ + K₂) / (K₁ * K₂)) *
      (1 - area γ a b / (Real.pi * normSq2 (γ t))) * dot2 (γ t) (outNormal γ t) +
  ((K₂ - K₁) / (K₁ * K₂)) *
      (∫ s in a..b, (1 - area γ a b / (Real.pi * normSq2 (γ s))) *
        dot2 (γ s) (outNormal γ s) * greenD1 (γ t) (γ s) (outNormal γ t) * speed γ s) +
  ((K₂ - K₁) / (K₁ * K₂)) * (area γ a b / Real.pi) *
      (∫ s in a..b, Real.log (Real.sqrt (normSq2 (γ s))) *
        greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s)

def MainClaim : Prop :=
  (∀ (k : ℝ), 2 < k → ∀ (R J f : ℝ → ℝ) (t : ℝ),
    0 < R t → 0 < f t →
    deriv f t = ((k - 2) / R t ^ 2) * (J t - (k * (k ^ 2 - 1) / (k - 2)) / R t) * f t →
    (0 < deriv f t ↔ (k * (k ^ 2 - 1) / (k - 2)) / R t < J t) ∧
    (deriv f t < 0 ↔ J t < (k * (k ^ 2 - 1) / (k - 2)) / R t)) ∧
  (∀ (k : ℝ), 2 < k → ∀ (R J f : ℝ → ℝ) (t₀ t₁ : ℝ), t₀ ≤ t₁ →
    (∀ t ∈ Set.Icc t₀ t₁, 0 < R t) →
    (∀ t ∈ Set.Icc t₀ t₁, J t = (k * (k ^ 2 - 1) / (k - 2)) / R t) →
    (∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt f (((k - 2) / R t ^ 2) * (J t - (k * (k ^ 2 - 1) / (k - 2)) / R t) * f t) t) →
    ∀ t ∈ Set.Icc t₀ t₁, f t = f t₀) ∧
  (∀ (R : ℝ → ℝ) (J T : ℝ), 0 ≤ T →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt R (deriv R t) t) →
    (∀ t ∈ Set.Icc 0 T, R t * deriv R t = J) →
    ∀ t ∈ Set.Icc 0 T, R t ^ 2 = R 0 ^ 2 + 2 * J * t) ∧
  (∀ (K₁ K₂ J τ κ V xdotn normSqx lnx γ₁ γ₂ I₁ I₂ : ℝ),
    K₁ ≠ 0 → K₂ ≠ 0 → normSqx ≠ 0 →
    γ₂ - ((K₂ - K₁) / (K₁ * K₂)) * J * lnx = τ * κ →
    I₁ - (1 / 2) * γ₁ + I₂ - (J / K₁) * (xdotn / normSqx) = -V / K₁ →
    I₁ + (1 / 2) * γ₁ + I₂ - (J / K₂) * (xdotn / normSqx) = -V / K₂ →
    γ₂ = τ * κ + ((K₂ - K₁) / (K₁ * K₂)) * J * lnx ∧
    γ₁ = ((K₂ - K₁) / (K₁ * K₂)) * (V - J * (xdotn / normSqx)) ∧
    (1 / 2) * (K₁ + K₂) * γ₁ + (K₂ - K₁) * I₁ = (K₁ - K₂) * I₂ ∧
    (1 / 2) * (K₁ + K₂) * (V - J * (xdotn / normSqx)) + K₁ * K₂ * I₁ = -K₁ * K₂ * I₂) ∧
  (∀ (τ K₁ K₂ : ℝ) (γ : ℝ → ℝ × ℝ) (a b t β : ℝ), 0 < β →
    (∀ s ∈ Set.uIcc a b, 0 < normSq2 (γ s)) →
    IntervalIntegrable (fun s =>
      greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s) MeasureTheory.volume a b →
    IntervalIntegrable (fun s =>
      Real.log (Real.sqrt (normSq2 (γ s))) *
      greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s) MeasureTheory.volume a b →
    (∫ s in a..b, greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s) = 0 →
    opM τ (scaleCurve β γ) a b t = β ^ (-2 : ℤ) * opM τ γ a b t ∧
    opG K₁ K₂ (scaleCurve β γ) a b t = β * opG K₁ K₂ γ a b t ∧
    (∀ C : ℝ, opM τ γ a b t + C * opG K₁ K₂ γ a b t = 0 →
      opM τ (scaleCurve β γ) a b t + (C / β ^ 3) * opG K₁ K₂ (scaleCurve β γ) a b t = 0)) ∧
  (∀ (R : ℝ → ℝ) (C T : ℝ), 0 ≤ T →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt R (deriv R t) t) →
    (∀ t ∈ Set.Icc 0 T, deriv R t * R t ^ 2 = C) →
    ∀ t ∈ Set.Icc 0 T, R t ^ 3 = R 0 ^ 3 + 3 * C * t)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2401_02108
