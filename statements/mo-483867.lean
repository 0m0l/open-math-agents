import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A confining Schrödinger evolution with no off-diagonal Lp estimates

Source: https://mathoverflow.net/questions/483867
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The quadratic potential of frequency 2π gives the identity at time one.
We specify the oscillator by a complete Schwartz eigenbasis. The time-one
action is its spectral series. Failure of the Lp to Lq estimates is
stated on the Schwartz test space, so it excludes any bounded extension.
-/

namespace OMA.S_mo_483867

open MeasureTheory
open scoped BigOperators ENNReal NNReal SchwartzMap

noncomputable section

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev State (d : ℕ) := Lp ℂ 2 (volume : Measure (Point d))
abbrev MultiIndex (d : ℕ) := Fin d → ℕ

def oscillatorEnergy {d : ℕ} (m : MultiIndex d) : ℝ :=
  2 * Real.pi * (2 * ((∑ j, m j : ℕ) : ℝ) + (d : ℝ))

def timeOne {d : ℕ} (B : HilbertBasis (MultiIndex d) ℂ (State d))
    (f : State d) : State d :=
  ∑' m, (Complex.exp (Complex.I * (oscillatorEnergy m : ℂ)) * B.repr f m) • B m

def hasBound {d : ℕ} (B : HilbertBasis (MultiIndex d) ℂ (State d))
    (p q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ φ : 𝓢(Point d, ℂ),
    eLpNorm (⇑(timeOne B (φ.toLp 2 volume))) q volume ≤
      (C : ℝ≥0∞) * eLpNorm (⇑φ) p volume

theorem main :
    ∀ d : ℕ, 0 < d →
      ∃ (B : HilbertBasis (MultiIndex d) ℂ (State d))
        (ψ : MultiIndex d → 𝓢(Point d, ℂ)),
        (∀ m, (ψ m).toLp 2 volume = B m) ∧
        (∀ m x, -Laplacian.laplacian (⇑(ψ m)) x +
          (((2 * Real.pi)^2 * ‖x‖^2 : ℝ) : ℂ) * ψ m x =
            (oscillatorEnergy m : ℂ) * ψ m x) ∧
        (∀ f : State d, timeOne B f = f) ∧
        (∀ p q : ℝ≥0∞, 1 ≤ p → p < ⊤ → 1 ≤ q → q < ⊤ → p ≠ q →
          ¬ hasBound B p q) := by
  sorry

end

end OMA.S_mo_483867
