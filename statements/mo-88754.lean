import Mathlib

/-!
# A meromorphic obstruction to the proposed Hankel factor

Source: https://mathoverflow.net/questions/88754
Credit: @asieke. Question by mohammad-83.

This addresses the explicit existence question in the final edit. The
author seeks a factor A(s) for all s relating the sine-weighted series
to k(s) as part of a meromorphic continuation. Even allowing poles and
requiring the equation only in the open absolute convergence sector of
the two displayed series, there is no such meromorphic factor on the
right half-plane Re s > 1. Thus it cannot be used in the further
functional equation. This conclusion concerns the proposed factor
and does not identify the original integral with the contour formula.

We also give the exact absolute convergence sector and a resonance
where the partial sums grow like i/2 times the harmonic sum, with a
converging remainder. This rules out a pointwise identity for all s
even without any regularity assumption on the factor.

The proposed meromorphic identity is required only at the
points where the factor is analytic, so values assigned at poles do
not affect the question. The index i represents the integer i+1.
-/

open Filter Topology

noncomputable section
namespace OMA.S_mo_88754

def coeff (s : ℂ) (i : ℕ) : ℂ :=
  (riemannZeta ((↑(i+1 : ℕ) : ℂ) * s) - 1) / (↑(i+1 : ℕ) : ℂ)

def sector (s : ℂ) : Prop :=
  1 < s.re ∧ Real.pi * |s.im| < Real.log 2 * s.re

def weighted (s : ℂ) (i : ℕ) : ℂ :=
  Complex.sin ((↑(i+1 : ℕ) : ℂ) * (Real.pi * s)) * coeff s i

def root : ℂ := 4 * Real.pi * Complex.I / (↑(Real.log 2) + Real.pi * Complex.I)

def partialSum (N : ℕ) : ℂ := ∑ i ∈ Finset.range N, weighted root i

def harmonicSum (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, (1 / ((i:ℝ)+1))

theorem main :
    (∀ s : ℂ, 1 < s.re → Summable (coeff s) ∧ (Summable (weighted s) ↔ sector s)) ∧
    (∃ c : ℂ, Tendsto (fun N => (2/Complex.I)*partialSum N - ↑(harmonicSum N))
      atTop (𝓝 c) ∧ ∀ d : ℂ, ¬ Tendsto partialSum atTop (𝓝 d)) ∧
    ¬ ∃ A : ℂ → ℂ, MeromorphicOn A {s | 1 < s.re} ∧
      ∀ s : ℂ, sector s → AnalyticAt ℂ A s →
        HasSum (weighted s)
          (A s * ∑' i, coeff s i) := by
  sorry

end OMA.S_mo_88754
end
