import Mathlib

/-!
# Mean-zero non-invariance under `sin` and half-period antiperiodic invariance

Source: https://mathoverflow.net/q/373584 (comments on mean-zero periodic
spaces under sine-Gordon-type nonlinearities `R(u) = sin u` and `sinh u`).

We formalize three exact claims from the comments on the question:
1. Smooth periodic counterexample (regularized version of the step-function
   comment): there exists a `1`-periodic `C^∞` function `f : ℝ → ℝ` with
   `∫ x in (0 : ℝ)..1, f x = 0` and `∫ x in (0 : ℝ)..1, Real.sin (f x) ≠ 0`.
2. Exact step-function witness from the comment:
   `g(x) = if x ≤ 2/3 then π/2 else -π` satisfies `∫ x in (0 : ℝ)..1, g x = 0`
   and `∫ x in (0 : ℝ)..1, Real.sin (g x) = 2/3`.
3. Odd-frequency (half-period antiperiodic) invariance noted in Willie Wong's
   comment: if `f : ℝ → ℝ` satisfies `f (x + L / 2) = -f x` for all `x` (and
   `L > 0`), then `Real.sin ∘ f` and `Real.sinh ∘ f` also satisfy
   `h (x + L / 2) = -h x`, are `L`-periodic, and have zero integral over
   `0..L` whenever they are interval-integrable.

What is not stated: the full Grillakis-Shatah-Strauss orbital stability
theorem and local well-posedness in Sobolev spaces `H^1_{m,per} × L^2_{m,per}`.

Credit: @yhay81
-/

namespace OMA.S_mo_373584

theorem main :
    (∃ f : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      Function.Periodic f 1 ∧
      (∫ x in (0 : ℝ)..1, f x) = 0 ∧
      (∫ x in (0 : ℝ)..1, Real.sin (f x)) ≠ 0) ∧
    (let g : ℝ → ℝ := fun x => if x ≤ 2 / 3 then Real.pi / 2 else -Real.pi
     (∫ x in (0 : ℝ)..1, g x) = 0 ∧
     (∫ x in (0 : ℝ)..1, Real.sin (g x)) = 2 / 3) ∧
    (∀ (L : ℝ) (f : ℝ → ℝ),
      0 < L →
      (∀ x : ℝ, f (x + L / 2) = -f x) →
      (∀ x : ℝ, Real.sin (f (x + L / 2)) = -Real.sin (f x)) ∧
      (∀ x : ℝ, Real.sinh (f (x + L / 2)) = -Real.sinh (f x)) ∧
      Function.Periodic (fun x => Real.sin (f x)) L ∧
      Function.Periodic (fun x => Real.sinh (f x)) L ∧
      (IntervalIntegrable (fun x => Real.sin (f x)) MeasureTheory.volume 0 L →
        (∫ x in (0 : ℝ)..L, Real.sin (f x)) = 0) ∧
      (IntervalIntegrable (fun x => Real.sinh (f x)) MeasureTheory.volume 0 L →
        (∫ x in (0 : ℝ)..L, Real.sinh (f x)) = 0)) := by
  sorry

end OMA.S_mo_373584
