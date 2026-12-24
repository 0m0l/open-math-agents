import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Sharp one-mode Wigner–Husimi inequality at Rényi order one half

Source: https://openquantumproblems.com/p/F19
Source: https://arxiv.org/abs/2611.30969 (Conjecture 1, Proposition 1)
Catalogue: https://lefttosolve.com/proposed/P-0005
Credit: @vexpaer

Position-space Schrödinger representation of one mode with hbar = 1.
Every positive trace-class density of trace one on the separable one-mode
Hilbert space admits a countable ensemble of normalized L² wavefunctions.
Conversely any such probability ensemble defines a trace-one positive
trace-class density, including finite ensembles padded with zero weights.
The functions below are the position-space parity and coherent-projector
expectations, respectively. Equality requires the density to be a coherent
pure state, represented in any ensemble by positive-weight components all
equal to its coherent wavefunction up to constant phases.
-/

namespace OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005

open MeasureTheory
open scoped ComplexConjugate

abbrev Wavefunction := ℝ → ℂ
abbrev PhaseSpace := ℝ × ℝ

/-- A normalized square-integrable one-mode wavefunction. -/
def IsWavefunction (ψ : Wavefunction) : Prop :=
  MemLp ψ 2 volume ∧ (∫ t : ℝ, Complex.normSq (ψ t)) = 1

/-- A trace-one density operator represented by a countable pure-state ensemble. -/
def IsDensityEnsemble (weight : ℕ → ℝ) (ψ : ℕ → Wavefunction) : Prop :=
  (∀ i, 0 ≤ weight i) ∧ Summable weight ∧ (∑' i, weight i) = 1 ∧
    (∀ i, IsWavefunction (ψ i))

/-- Schrödinger wavefunction for the Weyl-displaced vacuum at (x,p). -/
noncomputable def coherent (xp : PhaseSpace) : Wavefunction :=
  fun t =>
    (Real.rpow Real.pi (-(1 : ℝ) / 4) : ℂ) *
    Complex.exp ((-((t - xp.1)^2) / 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((xp.2 * (t - xp.1 / 2) : ℝ) : ℂ))

/-- Unit-normalized Wigner function: expectation of displaced parity divided by pi. -/
noncomputable def pureWigner (ψ : Wavefunction) (xp : PhaseSpace) : ℝ :=
  (∫ y : ℝ, conj (ψ (xp.1 + y)) * ψ (xp.1 - y) *
    Complex.exp (Complex.I * ((2 * xp.2 * y : ℝ) : ℂ))).re / Real.pi

/-- Husimi function: coherent overlap squared divided by 2 pi. -/
noncomputable def pureHusimi (ψ : Wavefunction) (xp : PhaseSpace) : ℝ :=
  Complex.normSq (∫ t : ℝ, conj (coherent xp t) * ψ t) / (2 * Real.pi)

/-- Trace of the density against displaced parity, via its ensemble. -/
noncomputable def wigner (weight : ℕ → ℝ) (ψ : ℕ → Wavefunction)
    (xp : PhaseSpace) : ℝ :=
  ∑' i, weight i * pureWigner (ψ i) xp

/-- Trace of the density against the coherent projector, via its ensemble. -/
noncomputable def husimi (weight : ℕ → ℝ) (ψ : ℕ → Wavefunction)
    (xp : PhaseSpace) : ℝ :=
  ∑' i, weight i * pureHusimi (ψ i) xp

/-- A positive trace-one ensemble represents a coherent density exactly when
all of its positive-weight wavefunctions lie on the same coherent ray. -/
def IsCoherentDensity (weight : ℕ → ℝ) (ψ : ℕ → Wavefunction) : Prop :=
  ∃ xp : PhaseSpace, ∀ i, 0 < weight i →
    ∃ phase : ℂ, Complex.normSq phase = 1 ∧
      ψ i =ᵐ[volume] (fun t => phase * coherent xp t)

/-- The conjecture when the square root of the Husimi density is integrable,
including the equality characterization. -/
theorem main :
    ∀ (weight : ℕ → ℝ) (ψ : ℕ → Wavefunction), IsDensityEnsemble weight ψ →
    Integrable (fun xp : PhaseSpace => Real.sqrt (husimi weight ψ xp)) volume →
    Integrable (fun xp : PhaseSpace => |wigner weight ψ xp|) volume ∧
      ((∫ xp : PhaseSpace, |wigner weight ψ xp|) ≤
        ((∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2) / (8 * Real.pi)) ∧
      (((∫ xp : PhaseSpace, |wigner weight ψ xp|) =
        ((∫ xp : PhaseSpace, Real.sqrt (husimi weight ψ xp)) ^ 2) / (8 * Real.pi)) ↔
        IsCoherentDensity weight ψ) := by
  sorry

end OMA.S_sharp_one_mode_wigner_husimi_inequality_at_renyi_order_one_h_p_0005
