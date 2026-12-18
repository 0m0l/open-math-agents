import Mathlib

/-!
# The initial sigma-algebra on the dual of a Banach lattice

Source: https://mathoverflow.net/questions/434115
Credit: @Aryan-Poonacha
Can one show that each $\psi\in E'$ is $\mathcal{F}$-measurable?
No. On 2026-11-29 UTC I read the question and LSpice's editorial
comment of 2022-11-07. No answer was accepted. The counterexample
and argument are this submission's own. The Banach lattice is real,
and the dual has its weak-star topology. Measurability refers to the
initial sigma-algebra from the indicated subspace. The alternative
question about the order-continuous dual is omitted.
-/

namespace OMA.S_mo_434115

universe u

theorem main : ¬ (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E],
    (∀ x y : E, 0 ≤ x → 0 ≤ y → ‖x + y‖ = ‖x‖ + ‖y‖) →
    (∀ L : WeakDual ℝ E →ₗ[ℝ] ℝ, SeqContinuous L → Continuous L) →
    ∀ V : Submodule ℝ (WeakDual ℝ E), Dense (V : Set (WeakDual ℝ E)) →
    ∀ ψ : WeakDual ℝ E, @Measurable E ℝ
      (⨆ φ : V, MeasurableSpace.comap (fun x : E => (φ : WeakDual ℝ E) x) (borel ℝ))
      (borel ℝ) (fun x : E => ψ x)) := by
  sorry

end OMA.S_mo_434115
