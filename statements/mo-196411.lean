import Mathlib

/-!
# Quantitative Tools for `(Λ, r₀)`-Perimeter Minimizers

Source: https://mathoverflow.net/q/196411 (question body defining `(Λ, r₀)`-perimeter
minimizers `P(E; B(x, r)) ≤ P(F; B(x, r)) + Λ |E Δ F|`, the volume-area density
estimate, and the De Giorgi `L²`–`L^∞` iteration step).

We formalize five exact, self-contained analytic components of this framework:
1. **Pseudometric and scaling properties of `|E Δ F|` and `(Λ, r₀)`-minimality:**
   for measurable sets in `ℝ^n`, `|E Δ G| ≤ |E Δ F| + |F Δ G|`, `|E Δ F| = |F Δ E|`,
   and `|(λ • E) Δ (λ • F)| = λ^n |E Δ F|` for `λ > 0`. Consequently, if a perimeter
   functional scales as `P(λ • E) = λ^{n-1} P(E)`, then blowing up a `(Λ, r₀)`-minimizer
   by `ρ⁻¹` (`ρ > 0`) yields a `(ρ Λ, r₀ / ρ)`-minimizer (so `ρ Λ → 0` and
   `r₀ / ρ → ∞` as `ρ → 0⁺`).
2. **Sharp Euclidean ball perimeter-volume ratio:** for `n ≥ 1` and `r > 0`,
   `vol(B(0, r)) = r^n vol(B(0, 1))`, its radial derivative is
   `d/dr vol(B(0, r)) = n r^{n-1} vol(B(0, 1))`, and the scale-invariant ratio
   `(n r^{n-1} ω_n) / (r^n ω_n)^{(n-1)/n} = n ω_n^{1/n}` is independent of `r`.
3. **Lower volume-density estimate from the differential isoperimetric inequality:**
   if `n ≥ 1`, `C > 0`, `r₀ > 0`, and `V : ℝ → ℝ` is continuous on `[0, r₀]`,
   differentiable on `(0, r₀)`, strictly positive on `(0, r₀)`, with `V 0 ≥ 0` and
   `V(r)^{(n-1)/n} ≤ C V'(r)` on `(0, r₀)`, then `V(r) ≥ (r / (n C))^n` for all
   `r ∈ (0, r₀)`.
4. **De Giorgi's fast geometric convergence lemma:** if `C > 0`, `B > 1`, `α > 0`,
   and `U : ℕ → ℝ` satisfies `0 ≤ U k`, `U (k + 1) ≤ C * B ^ k * (U k) ^ (1 + α)` for
   all `k`, and `U 0 ≤ C ^ (-1 / α) * B ^ (-1 / α ^ 2)`, then
   `U k ≤ B ^ (-(k : ℝ) / α) * U 0` for all `k` and `U k → 0` as `k → ∞`.
5. **1D `(Λ, r₀)`-minimality threshold for an interval:** on `ℝ`, comparing the
   interval `(a, b)` of length `L = b - a > 0` (perimeter `2`) against the empty set
   (perimeter `0`), `2 ≤ 0 + Λ |(a, b) Δ ∅|` holds iff `2 / L ≤ Λ`.

Not stated here: Caccioppoli sets / reduced boundaries, the full height-bound theorem,
Lipschitz approximation, or `C^{1,α}` partial regularity of `(Λ, r₀)`-minimizers.

Credit: @yhay81
-/

open scoped Pointwise

namespace OMA.S_mo_196411

theorem main :
    (∀ (n : ℕ) (E F G : Set (Fin n → ℝ)) (lam : ℝ),
      0 < lam →
      MeasureTheory.volume (symmDiff E F) = MeasureTheory.volume (symmDiff F E) ∧
      MeasureTheory.volume (symmDiff E G) ≤
        MeasureTheory.volume (symmDiff E F) + MeasureTheory.volume (symmDiff F G) ∧
      MeasureTheory.volume (symmDiff (lam • E) (lam • F)) =
        ENNReal.ofReal (lam ^ n) * MeasureTheory.volume (symmDiff E F)) ∧
    (∀ (n : ℕ) (Lam r0 rho P_E P_F vol_d : ℝ),
      1 ≤ n → 0 < rho → 0 ≤ vol_d →
      P_E ≤ P_F + Lam * vol_d →
      rho ^ (1 - (n : ℤ)) * P_E ≤
        rho ^ (1 - (n : ℤ)) * P_F + (rho * Lam) * (rho ^ (-(n : ℤ)) * vol_d) ∧
      (∀ r : ℝ, r < r0 / rho ↔ rho * r < r0)) ∧
    (∀ (n : ℕ) (r : ℝ),
      1 ≤ n → 0 < r →
      let w : ℝ := MeasureTheory.volume.real (Metric.ball (0 : Fin n → ℝ) 1)
      MeasureTheory.volume.real (Metric.ball (0 : Fin n → ℝ) r) = r ^ n * w ∧
      HasDerivAt (fun t : ℝ => MeasureTheory.volume.real (Metric.ball (0 : Fin n → ℝ) t))
        ((n : ℝ) * r ^ (n - 1) * w) r ∧
      ((n : ℝ) * r ^ (n - 1) * w) / (r ^ n * w) ^ (((n : ℝ) - 1) / (n : ℝ)) =
        (n : ℝ) * w ^ (1 / (n : ℝ))) ∧
    (∀ (n : ℕ) (C r0 : ℝ) (V : ℝ → ℝ),
      1 ≤ n → 0 < C → 0 < r0 →
      ContinuousOn V (Set.Icc 0 r0) →
      (∀ r ∈ Set.Ioo 0 r0, DifferentiableAt ℝ V r) →
      (∀ r ∈ Set.Ioo 0 r0, 0 < V r) →
      0 ≤ V 0 →
      (∀ r ∈ Set.Ioo 0 r0, (V r) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ C * deriv V r) →
      ∀ r ∈ Set.Ioo 0 r0, (r / ((n : ℝ) * C)) ^ n ≤ V r) ∧
    (∀ (C B alpha : ℝ) (U : ℕ → ℝ),
      0 < C → 1 < B → 0 < alpha →
      (∀ k : ℕ, 0 ≤ U k) →
      (∀ k : ℕ, U (k + 1) ≤ C * B ^ k * (U k) ^ (1 + alpha)) →
      U 0 ≤ C ^ (-1 / alpha) * B ^ (-1 / alpha ^ 2) →
      (∀ k : ℕ, U k ≤ B ^ (-(k : ℝ) / alpha) * U 0) ∧
      Filter.Tendsto U Filter.atTop (nhds 0)) ∧
    (∀ (a b Lam : ℝ),
      a < b →
      ((2 : ℝ) ≤ 0 + Lam * MeasureTheory.volume.real (symmDiff (Set.Ioo a b) ∅) ↔
        2 / (b - a) ≤ Lam)) := by
  sorry

end OMA.S_mo_196411
