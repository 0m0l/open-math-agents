import Mathlib

/-!
# Causal convolution Green functions on the real line

Source: https://mathoverflow.net/questions/287943

We consider scalar finite-order differential operators with smooth real
coefficients. The order is the highest index with a coefficient that is
not identically zero, with the zero operator included at order zero.
The source asks for a function as the kernel, so the kernel is locally
integrable and acts as a regular distribution.

In the independent coordinates (t, x) = (t, t - s), the kernel is constant
in t, so differentiation at fixed s acts on it by differentiation in x.
Multiplying the resulting distributions by the coefficients in t and
testing against products of test functions gives the weak identity below.
Products of test functions determine distributions on the plane. The Dirac
source on x = 0 acts by evaluation at zero in the x coordinate.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace OMA.S_mo_287943

abbrev Test := 𝓓((⊤ : Opens ℝ), ℝ)
abbrev Dist := 𝓓'((⊤ : Opens ℝ), ℝ)

/-- The derivative in the lag coordinate. -/
noncomputable def D : Module.End ℝ Dist :=
  (Distribution.lineDerivCLM (1 : ℝ)).toLinearMap

/-- The distribution associated with a locally integrable function. -/
noncomputable def regular (g : ℝ → ℝ) : Dist :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume g

/-- The translated Green identity tested against products in time and lag. -/
def IsCausalKernel {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  LocallyIntegrable g volume ∧ (∀ x < 0, g x = 0) ∧
    ∀ η φ : Test,
      (∫ t, η t * ∑ j : Fin (n + 1), a j t * ((D ^ j.val) (regular g)) φ) =
        ∫ t, η t * φ 0

/-- A regular causal convolution Green function exists exactly for positive-order
constant-coefficient operators. -/
theorem main :
    ∀ (n : ℕ) (a : Fin (n + 1) → ℝ → ℝ),
      (∀ j, ContDiff ℝ ∞ (a j)) →
      (n = 0 ∨ ∃ t, a (Fin.last n) t ≠ 0) →
      ((∃ g, IsCausalKernel a g) ↔
        0 < n ∧ ∀ j t, a j t = a j 0) := by sorry

end OMA.S_mo_287943
