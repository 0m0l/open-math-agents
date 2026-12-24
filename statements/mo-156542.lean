import Mathlib

/-!
# Almost a Green formula

Source: https://mathoverflow.net/questions/156542

The concrete endpoint question asks whether vertical `H^{1/2}` regularity suffices
for the displayed Green formula on the upper half-space. For every dimension
`n ≥ 1`, take real-valued `v` in `L²(Ω)` with finite vertical `H^{1/2}` seminorm,
where `Ω = ℝ^{n-1} × (0, ∞)`. For every smooth test function `φ` of compact
support up to the boundary, the proposed identity is

`(1/2) ∫_Ω v² ∂ₙφ = -∫_Ω (∂ₙv) v φ - (1/2) ∫_{ℝ^{n-1}} v(x',0)² φ(x',0)`.

The integrals are Lebesgue integrals, the normal derivative is weak, and the
boundary value is a trace. The trace is expressed as an essential `L²` limit
on compact horizontal sets. The squared `H^{1/2}` seminorm integrates
`|v(x',s)-v(x',t)|² / |s-t|²` over the horizontal space and both positive times.
The integrand on the time diagonal is set to zero, which does not affect the integral.
The parameter `d` below is `n - 1`, so `d = 0` includes the half-line.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_156542

abbrev Horizontal (d : ℕ) := Fin d → ℝ

abbrev Point (d : ℕ) := Horizontal d × ℝ

noncomputable def timeMeasure : Measure ℝ := volume.restrict (Ioi 0)

noncomputable def halfMeasure (d : ℕ) : Measure (Point d) :=
  (volume : Measure (Horizontal d)).prod timeMeasure

def Above {d : ℕ} : Set (Point d) := {p | 0 < p.2}

def ClosedHalf {d : ℕ} : Set (Point d) := {p | 0 ≤ p.2}

def IsTest {d : ℕ} (φ : Point d → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ φ ClosedHalf ∧ HasCompactSupport (ClosedHalf.indicator φ)

noncomputable def normalDeriv {d : ℕ} (φ : Point d → ℝ) (p : Point d) : ℝ :=
  deriv (fun t => φ (p.1, t)) p.2

def HasWeakNormalDeriv {d : ℕ} (v g : Point d → ℝ) : Prop :=
  ∀ ψ : Point d → ℝ, ContDiff ℝ ⊤ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Above →
    Integrable (fun p => v p * normalDeriv ψ p) (halfMeasure d) ∧
    Integrable (fun p => g p * ψ p) (halfMeasure d) ∧
    (∫ p, v p * normalDeriv ψ p ∂halfMeasure d) =
      -(∫ p, g p * ψ p ∂halfMeasure d)

noncomputable def verticalEnergy {d : ℕ} (v : Point d → ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ∫⁻ t, ∫⁻ x : Horizontal d,
    ENNReal.ofReal ((v (x, s) - v (x, t)) ^ 2 / (s - t) ^ 2) ∂volume
      ∂timeMeasure ∂timeMeasure

def HasTrace {d : ℕ} (v : Point d → ℝ) (b : Horizontal d → ℝ) : Prop :=
  ∀ K : Set (Horizontal d), IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 δ)),
      (∫⁻ x in K, ENNReal.ofReal ((v (x, t) - b x) ^ 2) ∂volume) < ε

theorem main :
    ∀ (d : ℕ) (v : Point d → ℝ),
      Measurable v →
      Integrable (fun p => v p ^ 2) (halfMeasure d) →
      verticalEnergy v < ⊤ →
      ∃ (g : Point d → ℝ) (b : Horizontal d → ℝ),
        Measurable g ∧ Measurable b ∧ HasWeakNormalDeriv v g ∧ HasTrace v b ∧
        ∀ φ : Point d → ℝ, IsTest φ →
          Integrable (fun p => v p ^ 2 * normalDeriv φ p) (halfMeasure d) ∧
          Integrable (fun p => g p * v p * φ p) (halfMeasure d) ∧
          Integrable (fun x => b x ^ 2 * φ (x, 0)) volume ∧
          (1 / 2 : ℝ) * (∫ p, v p ^ 2 * normalDeriv φ p ∂halfMeasure d) =
            -(∫ p, g p * v p * φ p ∂halfMeasure d) -
              (1 / 2 : ℝ) * (∫ x, b x ^ 2 * φ (x, 0) ∂volume) := by
  sorry

end OMA.S_mo_156542
