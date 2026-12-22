import Mathlib

/-!
# Orderings of a pinned Brownian motion at four times
Source: https://mathoverflow.net/questions/97875

The asker looks at the ordering of `(0, B(1), ..., B(n-1))` for a Brownian motion `B` conditioned to
return to the origin at time `n`, and asks which permutations of `S_n` are least/most likely and
what their probabilities are. He reports numerically that for `n = 4` the permutations fall into
classes of equal probability.

Model: the increments `B(k) - B(k-1)` are iid standard Gaussians, and conditioning on `B(4) = 0`
turns the increment vector `x` into `x - mean(x)` (the projection onto the sum-zero hyperplane).
So the pinned path at integer times is `bridge x k = sum_{i < k} (x i - mean x)`, with `x` drawn from
the standard Gaussian measure on `EuclideanSpace ℝ (Fin 4)` (Mathlib's `stdGaussian`).

`ordering x = σ` means `bridge x (σ 0) < bridge x (σ 1) < bridge x (σ 2) < bridge x (σ 3)`.
Write `r = σ⁻¹` for the rank of each time, and call the pattern of the four cyclic comparisons
`r i < r (i+1)` its cyclic ascents. The result: with `t = arcsin (1/3)` there are exactly three
classes, each of size 8:
* 1 or 3 cyclic ascents (the ranks are cyclically monotone): probability `1/8 - 3 t / (4 π)` (about 0.0439);
* 2 cyclic ascents that alternate: probability `t / (4 π)` (about 0.0270, the least likely);
* 2 cyclic ascents that are adjacent: probability `t / (2 π)` (about 0.0541, the most likely).
(The three values times 8 sum to 1.) This gives the exact answer for `n = 4`; in particular the
distribution is not uniform and has three classes of size 8, not classes of size 4 and 8.
-/

namespace OMA.S_mo_97875

open MeasureTheory ProbabilityTheory

/-- The pinned walk at integer times: `bridge x k = ∑_{i<k} (x i - mean x)`. -/
noncomputable def bridge (x : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) : ℝ :=
  ∑ i : Fin 4, if i < k then x i - (∑ j : Fin 4, x j) / 4 else 0

/-- Cyclic ascents of the rank function `σ⁻¹`. -/
abbrev asc (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : Prop := σ⁻¹ i < σ⁻¹ (i + 1)

/-- The claimed probability of the ordering `σ`. -/
noncomputable def prob (σ : Equiv.Perm (Fin 4)) : ℝ :=
  if (Finset.univ.filter (fun i => asc σ i)).card = 1 ∨
      (Finset.univ.filter (fun i => asc σ i)).card = 3 then
    1 / 8 - 3 * Real.arcsin (1 / 3) / (4 * Real.pi)
  else if ∀ i : Fin 4, asc σ i ↔ ¬ asc σ (i + 1) then
    Real.arcsin (1 / 3) / (4 * Real.pi)
  else
    Real.arcsin (1 / 3) / (2 * Real.pi)

theorem main : ∀ σ : Equiv.Perm (Fin 4),
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).real
      {x | bridge x (σ 0) < bridge x (σ 1) ∧ bridge x (σ 1) < bridge x (σ 2) ∧
        bridge x (σ 2) < bridge x (σ 3)} = prob σ := by
  sorry

end OMA.S_mo_97875
