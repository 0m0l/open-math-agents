import Mathlib

/-!
Source: https://mathoverflow.net/questions/192210

For a bounded simply connected smooth plane domain with outward unit normal `v`, set
`Φ(x,y) = (i/4) H₀⁽¹⁾(k |x-y|)`. Let `Tψ` be the exterior normal derivative trace of
the double-layer potential with density `ψ`. The post claims that a parametrization
`z : [-1,1] → ∂Ω` gives
`(Tψ)(z(t)) = (1/|z'(t)|) ∫ ( (1/(2π))/(τ-t) ⋅ (ψ ∘ z)'(τ) + L(t,τ) ⋅ ψ(z(τ)) ) dτ`,
with `L` as given in the post, including the subtraction of `1/(π(τ-t)^2)`.

The plane is identified with ℂ. A smooth regular periodic parametrization that goes once
around the boundary describes its smoothness. The wave number is positive and the density
is smooth. The singular integral is read as a Cauchy principal value, centered at `τ = t`.
Its truncated integrals must exist. The exterior trace must also exist.
-/

namespace OMA.S_mo_192210

open MeasureTheory Set Filter Complex
open scoped Topology ContDiff

noncomputable section

def dot (x y : ℂ) : ℝ :=
  x.re * y.re + x.im * y.im

def besselTerm (r : ℝ) (n : ℕ) : ℝ :=
  (-((r / 2)^2))^n / (n.factorial : ℝ)^2

def besselJZero (r : ℝ) : ℝ :=
  ∑' n : ℕ, besselTerm r n

def besselYZero (r : ℝ) : ℝ :=
  (2 / Real.pi) * ((Real.log (r / 2) + Real.eulerMascheroniConstant) * besselJZero r -
    ∑' n : ℕ, (harmonic n : ℝ) * besselTerm r n)

/-- The order-zero series in DLMF 10.8.2, on the positive real axis. -/
def hankelZero (r : ℝ) : ℂ :=
  (besselJZero r : ℂ) + I * (besselYZero r : ℂ)

/-- The order-one function via the order-zero derivative, DLMF 10.6.3. -/
def hankelOne : ℝ → ℂ :=
  fun r => -deriv hankelZero r

def fundamental (k : ℝ) (x y : ℂ) : ℂ :=
  I / 4 * hankelZero (k * ‖x - y‖)

def doubleLayerIntegrand (k : ℝ) (v ψ : ℂ → ℂ) (x y : ℂ) : ℂ :=
  deriv (fun h : ℝ => fundamental k x (y + h • v y)) 0 * ψ y

def doubleLayer (Ω : Set ℂ) (k : ℝ) (v ψ : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∫ y in frontier Ω, doubleLayerIntegrand k v ψ x y ∂Measure.hausdorffMeasure 1

def HasNormalTrace (Ω : Set ℂ) (k : ℝ) (v ψ : ℂ → ℂ) (x q : ℂ) : Prop :=
  (∀ᶠ h in 𝓝[>] (0 : ℝ),
    IntegrableOn (doubleLayerIntegrand k v ψ (x + h • v x))
      (frontier Ω) (Measure.hausdorffMeasure 1)) ∧
  Tendsto (fun h : ℝ => deriv (fun u : ℝ => doubleLayer Ω k v ψ (x + u • v x)) h)
    (𝓝[>] (0 : ℝ)) (𝓝 q)

def IsParam (Ω : Set ℂ) (v : ℂ → ℂ) (z : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ z ∧ Function.Periodic z 2 ∧
  InjOn z (Ioc (-1) 1) ∧ z '' Ioc (-1) 1 = frontier Ω ∧
  ∀ t, deriv z t ≠ 0 ∧ ‖v (z t)‖ = 1 ∧ dot (v (z t)) (deriv z t) = 0 ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), z t + h • v (z t) ∉ closure Ω

/-- The three Hankel terms of the posted kernel. -/
def hankelKernel (k : ℝ) (x y a b : ℂ) : ℂ :=
  let d := x - y
  let r := ‖d‖
  let h0 := hankelZero (k * r)
  let h1 := hankelOne (k * r)
  let radialTerm := (-I / 2) * Complex.ofReal (dot a d * dot b d / r^2) *
    ((k : ℂ)^2 * h0 - 2 * (k : ℂ) * h1 / (r : ℂ))
  let tangentTerm := (I * (k : ℂ) / 2) * Complex.ofReal (dot a b / r) * h1
  let waveTerm := (I * (k : ℂ)^2 / 2) * h0 * Complex.ofReal (dot a b)
  radialTerm - tangentTerm + waveTerm

def pole (s : ℝ) : ℂ :=
  ((1 / (Real.pi * s^2) : ℝ) : ℂ)

def integrand (k : ℝ) (z : ℝ → ℂ) (ψ : ℂ → ℂ) (t s : ℝ) : ℂ :=
  let τ := t + s
  (1 / ((2 * Real.pi * s : ℝ) : ℂ)) * deriv (ψ ∘ z) τ +
    (hankelKernel k (z t) (z τ) (deriv z t) (deriv z τ) - pole s) * ψ (z τ)

def cutoff (f : ℝ → ℂ) (a b ε : ℝ) : ℂ :=
  (∫ s in a..max a (-ε), f s) + ∫ s in min b ε..b, f s

def HasPV (f : ℝ → ℂ) (a b : ℝ) (q : ℂ) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ),
    IntervalIntegrable f volume a (max a (-ε)) ∧ IntervalIntegrable f volume (min b ε) b) ∧
  Tendsto (cutoff f a b) (𝓝[>] (0 : ℝ)) (𝓝 q)

theorem main : ∀ (Ω : Set ℂ) (k : ℝ) (v ψ : ℂ → ℂ) (z : ℝ → ℂ),
    IsOpen Ω → Bornology.IsBounded Ω → SimplyConnectedSpace Ω →
    0 < k → IsParam Ω v z → ContDiff ℝ ∞ ψ →
    ∀ t : ℝ, t ∈ Icc (-1) 1 →
    ∃ q : ℂ, HasNormalTrace Ω k v ψ (z t) q ∧
      HasPV (integrand k z ψ t) (-1 - t) (1 - t) ((‖deriv z t‖ : ℂ) * q) := by
  sorry

end

end OMA.S_mo_192210
