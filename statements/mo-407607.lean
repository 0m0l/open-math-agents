import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Failure of time analyticity for hyperbolic equations with smooth data

Source: https://mathoverflow.net/questions/407607

The question asks for time-analytic solutions for every choice of smooth coefficients
and initial data. We test that universal claim on its constant-coefficient wave
equation, setting the four lower-order coefficients to zero. The time derivative is
the second coordinate, and the spatial derivative is the first coordinate.
Analyticity at x = 0, t = 0 is necessary for the requested time analyticity.
-/

noncomputable section
open Set
open scoped ContDiff

namespace OMA.S_mo_407607

abbrev Point := ℝ × ℝ

def strip (r : ℝ) : Set Point := Prod.snd ⁻¹' Ioo (-r) r

def spatial : Point := (1, 0)

def temporal : Point := (0, 1)

def directional (v : Point) (u : Point → ℝ) (z : Point) :=
  fderiv ℝ u z v

def wave (r : ℝ) (u : Point → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (strip r) ∧
    ∀ z ∈ strip r,
      fderiv ℝ (fderiv ℝ u) z temporal temporal =
        fderiv ℝ (fderiv ℝ u) z spatial spatial

theorem main : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∃ (r : ℝ) (u : Point → ℝ), 0 < r ∧ wave r u ∧
      (∀ x, u (x, 0) = f x) ∧
      (∀ x, directional temporal u (x, 0) = g x) ∧
      AnalyticAt ℝ (fun t : ℝ => u (0, t)) 0 := by
  sorry

end OMA.S_mo_407607
