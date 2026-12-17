import Mathlib

/-!
# Minimal singularities and pluriharmonic perturbations
Source: https://mathoverflow.net/questions/283687

The first question is false even for the hyperplane line bundle on the
complex projective line. The second is true in every complex dimension.
The projective line is presented in its two standard affine coordinates
`z` and `w = 1/z`. All line-bundle data are given in these coordinates.
-/

open Filter Set MeasureTheory Real
open scoped Topology ENNReal

namespace OMA.S_mo_283687

/-- The compatibility of polynomial sections of the hyperplane bundle. -/
def OOneSection (p q : Polynomial ℂ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → p.eval z = z * q.eval z⁻¹

/-- Two sections giving the identity map to the projective line. In the
two affine charts their homogeneous coordinates are `[1:z]` and `[w:1]`.
This exhibits the hyperplane bundle as very ample, hence nef and big. -/
def HyperplaneEmbedding : Prop :=
  ∃ p₀ p₁ q₀ q₁ : Polynomial ℂ,
    OOneSection p₀ q₀ ∧ OOneSection p₁ q₁ ∧
    (∀ z : ℂ, p₀.eval z = 1 ∧ p₁.eval z = z) ∧
    (∀ w : ℂ, q₀.eval w = w ∧ q₁.eval w = 1)

/-- Transform the weight according to the change of local frame of O(1). -/
def OOneWeights (u v : ℂ → EReal) : Prop :=
  ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹ + ((Real.log (‖z‖ ^ 2)) : ℝ)

/-- Local submean criterion for a continuous subharmonic weight on a curve. -/
def ContinuousSubharmonic (u : ℂ → ℝ) : Prop :=
  Continuous u ∧
    ∀ z : ℂ, ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → u z ≤ circleAverage u z r

/-- Minimal singularities on the projective line. The comparison is proved
against the larger class of all upper semicontinuous compatible weights,
which includes the plurisubharmonic weights of semipositive metrics. -/
def MinimalOOneWeights (u v : ℂ → ℝ) : Prop :=
  ∀ a b : ℂ → EReal, UpperSemicontinuous a → UpperSemicontinuous b →
    (∀ z, a z ≠ ⊤) → (∀ w, b w ≠ ⊤) → OOneWeights a b →
    ∃ C : ℝ, (∀ z, a z ≤ ((u z + C : ℝ) : EReal)) ∧
      (∀ w, b w ≤ ((v w + C : ℝ) : EReal))

/-- Pluriharmonicity at a point, expressed by a local holomorphic real part. -/
def PluriharmonicAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ψ : E → ℝ) (x : E) : Prop :=
  ∃ g : E → ℂ, AnalyticAt ℂ g x ∧ ψ =ᶠ[𝓝 x] fun y ↦ (g y).re

/-- The usual multiplier weight, with the appropriate value at a pole.
The convention is that integrability is tested against `exp (-2φ)`. -/
noncomputable def multiplierWeight (t : EReal) : ℝ≥0∞ :=
  if t = ⊥ then ∞ else if t = ⊤ then 0 else ENNReal.ofReal (Real.exp (-2 * t.toReal))

/-- Membership in the multiplier ideal at a point, on analytic representatives
of holomorphic germs. Finiteness on some ball is a germ property. -/
def MultiplierGerms {n : ℕ} (φ : (Fin n → ℂ) → EReal)
    (x : Fin n → ℂ) : Set ((Fin n → ℂ) → ℂ) :=
  {f | AnalyticAt ℂ f x ∧ ∃ r : ℝ, 0 < r ∧
    (∫⁻ y in Metric.ball x r, ENNReal.ofReal (‖f y‖ ^ 2) * multiplierWeight (φ y)) < ∞}

/-- The Fubini–Study weight in either affine chart. -/
noncomputable def fs (z : ℂ) : ℝ := Real.log (1 + ‖z‖ ^ 2)

/-- Both conclusions of the question. -/
theorem main :
    (HyperplaneEmbedding ∧ OOneWeights (fun z ↦ fs z) (fun w ↦ fs w) ∧
      ContinuousSubharmonic fs ∧ MinimalOOneWeights fs fs ∧ ¬ PluriharmonicAt fs 0) ∧
    (∀ (n : ℕ) (x : Fin n → ℂ) (φ : (Fin n → ℂ) → EReal) (ψ : (Fin n → ℂ) → ℝ),
      PluriharmonicAt ψ x →
      MultiplierGerms (fun y ↦ φ y + (ψ y : EReal)) x = MultiplierGerms φ x) := by sorry

end OMA.S_mo_283687
