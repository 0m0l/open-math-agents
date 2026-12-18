import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Basic

/-!
# Examples of diffusion generators with pure point spectrum

Source: https://mathoverflow.net/questions/181727 (herrsimon, final clarification)
Credit: @samuelkahessay

The question asks for another example. A repeated strictly negative eigenvalue
distinguishes this example from the three one-dimensional polynomial models.
We use the complexification of L². A complete eigenbasis with nonpositive
eigenvalues and only finitely many modes above each cutoff expresses discreteness
and positivity of -L. The diffusion identity is on a real test algebra whose
complexification contains every eigenvector and is therefore an operator core.
-/

namespace OMA.S_mo_181727

open MeasureTheory
open scoped ContDiff

theorem main :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MeasurableSpace E) (μ : Measure E)
      (L : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (e : HilbertBasis ℤ ℂ (Lp ℂ 2 μ))
      (a : ℤ → ℝ) (D : Subalgebra ℝ (E → ℝ)) (A : (E → ℝ) → E → ℝ),
      TopologicalSpace.SeparableSpace E ∧ BorelSpace E ∧ IsProbabilityMeasure μ ∧
      IsSelfAdjoint L ∧
      (∀ n, (e n, (a n : ℂ) • e n) ∈ L.graph) ∧
      (∀ n, a n ≤ 0) ∧ (∀ b : ℝ, {n | b ≤ a n}.Finite) ∧
      (∃ n m, n ≠ m ∧ a n = a m ∧ a n < 0) ∧
      (∀ n, ∃ f ∈ D, ∃ g ∈ D, ⇑(e n) =ᵐ[μ] fun x => (f x : ℂ) + (g x : ℂ) * Complex.I) ∧
      (∀ f ∈ D, A f ∈ D ∧ ∃ u v : Lp ℂ 2 μ, (u, v) ∈ L.graph ∧
        ⇑u =ᵐ[μ] (fun x => (f x : ℂ)) ∧ ⇑v =ᵐ[μ] (fun x => (A f x : ℂ))) ∧
      A 1 = 0 ∧
      ∀ f ∈ D, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
        φ ∘ f ∈ D ∧ ∀ x,
          let Γ := (A (f * f) x - 2 * f x * A f x) / 2
          0 ≤ Γ ∧ A (φ ∘ f) x = deriv φ (f x) * A f x + deriv (deriv φ) (f x) * Γ := by
  sorry

end OMA.S_mo_181727
