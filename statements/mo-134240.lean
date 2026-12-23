import Mathlib

/-!
# MathOverflow 134240
Source: https://mathoverflow.net/questions/134240
Credit: @agi2029

The question (DiPerna–Lions, Boltzmann equation): what does one gain from knowing that a
renormalized solution is also a distributional solution? The precise statement formalized:
for the Boltzmann equation `∂ₜf + v · ∇ₓf = Q(f, f)` on `t > 0`, `x, v ∈ ℝᴺ`, with initial
datum `f₀`, every nonnegative renormalized solution in the sense of DiPerna–Lions whose gain
and loss terms `Q⁺(f, f)`, `Q⁻(f, f)` are locally integrable (up to `t = 0`) is a
distributional solution, initial datum included. That is, the equation itself holds when
tested against every smooth compactly supported function.

Conventions:
* collision operator `Q(f,f)(t,x,v) = ∫∫ B(v - w, e) (f(v') f(w') - f(v) f(w)) de dw` over
  `w ∈ ℝᴺ` and unit vectors `e`, with `v' = v - ((v - w) · e) e`, `w' = w + ((v - w) · e) e`
  (all at the same `t, x`) and any nonnegative collision kernel `B`;
* renormalizing functions: `β` with `β 0 = 0`, `C¹` on `[0, ∞)`, `|β'(s)| ≤ C / (1 + s)`;
* both weak formulations are tested against `ψ ∈ C_c^∞(ℝ × ℝᴺ × ℝᴺ)`, so `ψ(0, ·)` carries
  the initial datum. The hypothesis that the `w, e` integrals converge a.e. only makes the
  collision operator mean what it should.
Not formalized: the converse (a distributional solution is renormalized) and the existence
theory.
-/

namespace OMA.S_mo_134240
open MeasureTheory Filter Topology
open scoped ContDiff

/-- Positions and velocities in `ℝᴺ`. -/
abbrev Vec (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- A point `(t, x, v)`: time, position, velocity. -/
abbrev Phase (N : ℕ) := ℝ × Vec N × Vec N

/-- Smooth (`C^∞`) compactly supported test functions on `ℝ × ℝᴺ × ℝᴺ`. -/
def IsTest {N : ℕ} (ψ : Phase N → ℝ) : Prop := ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ

/-- Free-transport derivative `∂ₜψ + v · ∇ₓψ` at `(t, x, v)`. -/
noncomputable def transport {N : ℕ} (ψ : Phase N → ℝ) (z : Phase N) : ℝ :=
  fderiv ℝ ψ z (1, z.2.2, 0)

/-- Post-collision velocity `v' = v - ((v - w) · e) e` for a unit vector `e`. -/
noncomputable def postV {N : ℕ} (v w e : Vec N) : Vec N := v - (inner ℝ (v - w) e) • e

/-- Post-collision velocity `w' = w + ((v - w) · e) e`. -/
noncomputable def postW {N : ℕ} (v w e : Vec N) : Vec N := w + (inner ℝ (v - w) e) • e

/-- Integration over the partner velocity `w ∈ ℝᴺ` and the unit vector `e`. -/
noncomputable def collMeasure (N : ℕ) : Measure (Vec N × Metric.sphere (0 : Vec N) 1) :=
  (volume : Measure (Vec N)).prod (volume : Measure (Vec N)).toSphere

/-- Integrand of the gain term `Q⁺(f, f)` at `z = (t, x, v)`. -/
noncomputable def gainIntegrand {N : ℕ} (B : Vec N → Vec N → ℝ) (f : Phase N → ℝ)
    (z : Phase N) (p : Vec N × Metric.sphere (0 : Vec N) 1) : ℝ :=
  B (z.2.2 - p.1) p.2 * f (z.1, z.2.1, postV z.2.2 p.1 p.2) * f (z.1, z.2.1, postW z.2.2 p.1 p.2)

/-- Integrand of the loss term `Q⁻(f, f)` at `z = (t, x, v)`. -/
noncomputable def lossIntegrand {N : ℕ} (B : Vec N → Vec N → ℝ) (f : Phase N → ℝ)
    (z : Phase N) (p : Vec N × Metric.sphere (0 : Vec N) 1) : ℝ :=
  B (z.2.2 - p.1) p.2 * f z * f (z.1, z.2.1, p.1)

/-- Gain term `Q⁺(f, f)`. -/
noncomputable def gain {N : ℕ} (B : Vec N → Vec N → ℝ) (f : Phase N → ℝ) (z : Phase N) : ℝ :=
  ∫ p, gainIntegrand B f z p ∂(collMeasure N)

/-- Loss term `Q⁻(f, f)`. -/
noncomputable def loss {N : ℕ} (B : Vec N → Vec N → ℝ) (f : Phase N → ℝ) (z : Phase N) : ℝ :=
  ∫ p, lossIntegrand B f z p ∂(collMeasure N)

/-- The Boltzmann collision operator `Q(f, f) = Q⁺(f, f) - Q⁻(f, f)`. -/
noncomputable def Q {N : ℕ} (B : Vec N → Vec N → ℝ) (f : Phase N → ℝ) (z : Phase N) : ℝ :=
  gain B f z - loss B f z

/-- `f` solves the Boltzmann equation with initial datum `f₀` in the sense of distributions. -/
def IsWeakSolution {N : ℕ} (B : Vec N → Vec N → ℝ) (f : Phase N → ℝ)
    (f₀ : Vec N × Vec N → ℝ) : Prop :=
  ∀ ψ : Phase N → ℝ, IsTest ψ →
    (∫ z in Set.Ioi (0:ℝ) ×ˢ Set.univ, f z * transport ψ z + Q B f z * ψ z)
      + ∫ y, f₀ y * ψ (0, y) = 0

/-- DiPerna–Lions renormalizing functions: `β 0 = 0`, `β` is `C¹` on `[0, ∞)`, and
`|β'(s)| ≤ C / (1 + s)`. -/
def IsRenormalizer (β : ℝ → ℝ) : Prop :=
  β 0 = 0 ∧ (∀ s, 0 ≤ s → DifferentiableAt ℝ β s) ∧ ContinuousOn (deriv β) (Set.Ici 0) ∧
    ∃ C : ℝ, ∀ s, 0 ≤ s → |deriv β s| * (1 + s) ≤ C

/-- `f` is a renormalized solution with initial datum `f₀`: for every renormalizing `β`,
`∂ₜβ(f) + v · ∇ₓβ(f) = β'(f) Q(f, f)` with `β(f)(0) = β(f₀)`, in the sense of distributions. -/
def IsRenormalizedSolution {N : ℕ} (B : Vec N → Vec N → ℝ) (f : Phase N → ℝ)
    (f₀ : Vec N × Vec N → ℝ) : Prop :=
  ∀ β : ℝ → ℝ, IsRenormalizer β → ∀ ψ : Phase N → ℝ, IsTest ψ →
    (∫ z in Set.Ioi (0:ℝ) ×ˢ Set.univ,
        β (f z) * transport ψ z + deriv β (f z) * Q B f z * ψ z)
      + ∫ y, β (f₀ y) * ψ (0, y) = 0

theorem main : ∀ (N : ℕ) (B : Vec N → Vec N → ℝ) (f : Phase N → ℝ) (f₀ : Vec N × Vec N → ℝ),
    (∀ u e, 0 ≤ B u e) → Measurable f → (∀ z, 0 ≤ f z) → Measurable f₀ → (∀ y, 0 ≤ f₀ y) →
    LocallyIntegrableOn f (Set.Ici (0:ℝ) ×ˢ Set.univ) → LocallyIntegrable f₀ →
    (∀ᵐ z ∂(volume.restrict (Set.Ioi (0:ℝ) ×ˢ Set.univ)),
      Integrable (gainIntegrand B f z) (collMeasure N) ∧
        Integrable (lossIntegrand B f z) (collMeasure N)) →
    LocallyIntegrableOn (gain B f) (Set.Ici (0:ℝ) ×ˢ Set.univ) →
    LocallyIntegrableOn (loss B f) (Set.Ici (0:ℝ) ×ˢ Set.univ) →
    IsRenormalizedSolution B f f₀ → IsWeakSolution B f f₀ := by
  sorry

end OMA.S_mo_134240
