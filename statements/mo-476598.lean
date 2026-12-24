import Mathlib

/-!
# Reframing the Collatz conjecture using generating functions

Source: https://mathoverflow.net/questions/476598
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_476598

noncomputable section

open Filter
open scoped Topology

/-- The generating kernel encoding the accelerated Collatz recursion. -/
def collatzKernel (x y : ℂ) : ℂ :=
  x / (1 - x ^ 2 * y) + 1 / (1 - x ^ 4 * y ^ 3) +
    x ^ 2 * y ^ 4 / (1 - x ^ 4 * y ^ 6)

/-- Composition of generating kernels, expressed by the unit-circle contour
integral from the source. -/
def step (g : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∮ z in C(0, 1), z⁻¹ * collatzKernel x z⁻¹ * g z y

/-- The iterates of the Collatz generating kernel, with the original kernel
as iteration zero. -/
def iteratedKernel (n : ℕ) : ℂ → ℂ → ℂ := Nat.iterate step n collatzKernel

/-- The limit formulation of the Collatz conjecture given in the question:
on the open unit bidisc, the iterated kernels converge pointwise to the
generating function of the constant sequence `1`. -/
theorem main : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
    Tendsto (fun n => iteratedKernel n x y) atTop (𝓝 ((1 - x)⁻¹)) := by
  sorry

end

end OMA.S_mo_476598
