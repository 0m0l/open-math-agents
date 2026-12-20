import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Pseudolocality without an input support restriction

Source: https://mathoverflow.net/questions/227611
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The symbol bounds are those of Lawson–Michelsohn, Spin Geometry,
Chapter III, Definition 3.1. The Fourier convention uses the positive
phase in inversion, as in the book's equation (3.1). The input
is represented by its Fourier transform in the weighted L² space
of arbitrary real Sobolev order. Testing in the output variable gives
an absolutely convergent representation of the distributional operator.
-/

namespace OMA.S_mo_227611

open MeasureTheory
open scoped ContDiff InnerProductSpace

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Fiber (r : ℕ) := EuclideanSpace ℂ (Fin r)
abbrev Symbol (d r : ℕ) := Space d → Space d → Fiber r →L[ℂ] Fiber r

def IsSymbol {d r : ℕ} (m : ℝ) (p : Symbol d r) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry p) ∧
    ∀ a b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : Space d,
      ‖iteratedFDeriv ℝ b
          (fun η => iteratedFDeriv ℝ a (fun y => p y η) x) ξ‖ ≤
        C * (1 + ‖ξ‖) ^ (m - (b : ℝ))

def pairing {d r : ℕ} (p : Symbol d r) (uHat : Space d → Fiber r)
    (φ : Space d → ℂ) : Fiber r :=
  ((2 * Real.pi) ^ (-(d : ℝ) / 2)) •
    ∫ ξ, (∫ x, (φ x * Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) • p x ξ) (uHat ξ)

def SmoothOn {d r : ℕ} (U : Set (Space d)) (T : (Space d → ℂ) → Fiber r) : Prop :=
  ∃ v : Space d → Fiber r, ContDiffOn ℝ ∞ v U ∧
    ∀ φ : Space d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      T φ = ∫ x, φ x • v x

theorem main :
    ∀ (d r : ℕ) (m s : ℝ) (p : Symbol d r) (uHat : Space d → Fiber r)
      (U : Set (Space d)), IsOpen U → IsSymbol m p →
      MemLp (fun ξ => ((1 + ‖ξ‖) ^ s) • uHat ξ) 2 volume →
      SmoothOn U (pairing (fun _ _ => ContinuousLinearMap.id ℂ (Fiber r)) uHat) →
      SmoothOn U (pairing p uHat) := by
  sorry

end

end OMA.S_mo_227611
