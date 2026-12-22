import Mathlib

/-!
Source: https://mathoverflow.net/questions/161284

Rubinstein and Sarnak use a smoothed sum over positive ordinates of Dirichlet L-function
zeros. Does its value at epsilon itself grow at least as fast as log of one over epsilon?
Here T is one over epsilon. The roots are enumerated in increasing order of ordinate, with
repetitions for multiplicity. The counting law N(t) asymptotic to c t log(t) is the classical
input explicitly used in the question. The proof applies to every such zero-counting sequence.

Comments on MathOverflow explain a corrected argument for the paper using another parameter.
There is no posted answer proving the estimate for the original parameter.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_161284

open Filter

structure Zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) where
  root : ℕ → ℂ
  count : ℝ → ℕ
  positive : ∀ i, 0 < (root i).im
  initial : ∀ i t, i < count t ↔ (root i).im ≤ t
  multiplicity : ∀ z : ℂ,
    ((Finset.range (count z.im)).filter (fun i => root i = z)).card =
      if 0 < z.im ∧ 0 < z.re ∧ z.re < 1 then analyticOrderNatAt χ.LFunction z else 0

noncomputable def kernel (T g : ℝ) : ℝ :=
  T * (Real.sin (g/T) * Real.sin ((g/T)/2)) / g^2

theorem main : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    (∀ a, (χ a).im = 0) → ∀ (Z : Zeros χ) (c : ℝ), 0 < c →
    Tendsto (fun t : ℝ => (Z.count t : ℝ) / (t * Real.log t)) atTop (nhds c) →
    ∀ᶠ T : ℝ in atTop, (c/25) * Real.log T ≤
      4 * ∑ i ∈ Finset.range (Z.count (T^2)), kernel T (Z.root i).im := by
  sorry

end OMA.S_mo_161284
