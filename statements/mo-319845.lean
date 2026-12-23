import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
Masur–Minsky's finite type hyperbolic setting with positive complexity.
C indexes essential nonperipheral simple closed curve classes, P the
conformal densities of finite positive area. For any conformal structure,
len p a denotes the infimum of lengths in class a. Use the length-area
definition of extremal length (equivalently inverse maximal annulus
modulus by the classical extremal annulus theorem).

Geometric inputs: a nonempty Bers pants decomposition of cuff lengths
at most B, depending only on topology, and the classical hyperbolic collar
lemma in Fermi coordinates. We use one side at any width w strictly below
arsinh(1/sinh(l/2)). Its metric is dr² + (l cosh r)² dθ² with r = wt.
Both t and θ are in I with normalized Lebesgue measure μ. The hypothesis
records the pullback density, integrability by Fubini, length bounded
above by each parallel loop's length and total area bounded below by
the integral over the embedded subcollar. No estimate on the modulus
or extremal length of a collar is used as input.
-/
namespace OMA.S_mo_319845

open MeasureTheory

abbrev I := Set.Icc (0:ℝ) 1

noncomputable def width (b : ℝ) := Real.arsinh (1 / Real.sinh (b / 2))

noncomputable def circ (l w : ℝ) (t : I) := l * Real.cosh (w * t.val)

theorem main :
    ∀ B : ℝ, 0 < B → ∃ e₀ : ℝ, 0 < e₀ ∧
    ∀ (C P : Type) [Nonempty P] (μ : Measure I) [IsProbabilityMeasure μ]
      (pants : Set C) (l : C → ℝ) (len : P → C → ℝ) (area : P → ℝ),
    pants.Nonempty → (∀ a ∈ pants, 0 < l a ∧ l a ≤ B) →
    (∀ p, 0 < area p) → (∀ p a, 0 ≤ len p a) →
    (∀ a ∈ pants, ∀ w : ℝ, 0 < w → w < width (l a) → ∀ p,
      ∃ ρ : I → I → ℝ,
        (∀ᵐ t ∂μ, Integrable (fun z => ρ t z * circ (l a) w t) μ ∧
          Integrable (fun z => (ρ t z)^2 * circ (l a) w t) μ ∧
          len p a ≤ ∫ z, ρ t z * circ (l a) w t ∂μ) ∧
        Integrable (fun t => ∫ z, (ρ t z)^2 * circ (l a) w t ∂μ) μ ∧
        w * (∫ t, ∫ z, (ρ t z)^2 * circ (l a) w t ∂μ ∂μ) ≤ area p) →
    ∃ a ∈ pants, sSup (Set.range (fun p => (len p a)^2 / area p)) ≤ e₀ := by
  sorry

end OMA.S_mo_319845
