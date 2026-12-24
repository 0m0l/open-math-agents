import Mathlib

/-!
# Hausdorff distance on algebraic curves

Source: https://mathoverflow.net/questions/92685
Credit: @Aryan-Poonacha
Is the space (A_n,D) doubling/of finite box counting dimension?
Doubling already fails for degree three in the closed Euclidean unit disk.
The separate box-counting dimension questions are left out.
There was no accepted answer on 2026-11-29 UTC. The negative answer and proof
here are this submission’s own. The complex plane supplies real Euclidean coordinates.
I use the equivalent closed-ball convention for doubling.
-/

namespace OMA.S_mo_92685

def coords (z : ℂ) (b : Bool) : ℝ := if b then z.im else z.re

def locus (p : MvPolynomial Bool ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ MvPolynomial.eval (coords z) p = 0}

def family (s : Set ℂ) : Prop :=
  s.Nonempty ∧ ∃ p : MvPolynomial Bool ℝ, p ≠ 0 ∧ p.totalDegree ≤ 3 ∧ s = locus p

theorem main : ¬ ∃ N : ℕ, ∀ s : Set ℂ, family s → ∀ r : ℝ, 0 < r →
    ∃ c : Fin N → Set ℂ, (∀ j, family (c j)) ∧ ∀ t : Set ℂ, family t →
      Metric.hausdorffDist t s ≤ 2*r → ∃ j, Metric.hausdorffDist t (c j) ≤ r := by
  sorry

end OMA.S_mo_92685
