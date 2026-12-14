import Mathlib

/-!
# Delange's Tauberian Theorem (Theorem I of Delange 1954)

Source: https://mathoverflow.net/questions/398287

MathOverflow question 398287 asks about modern treatments and generalizations of Theorem I from:

  H. Delange, *Généralisation du théorème de Ikehara*,
  Annales scientifiques de l'École Normale Supérieure, Série 3, Tome 71 (1954), no. 3, pp. 213–242.

This file formalizes Delange's Theorem I verbatim in its full Laplace-transform generality
(requiring only a continuous extension of `F^{(p)}` to the boundary line `Re s = a` away from `a`,
together with an integrable singularity bound at `s = a`, and no holomorphic continuation across
the line `Re s = a`):

Let `a > 0` and let `α : ℝ → ℝ` be non-negative and non-decreasing on `[0, ∞)` such that the
Laplace integral `f(s) = ∫_{0}^{∞} e^{-st} α(t) dt` converges for `Re s > a`.
Let `β : ℝ → ℝ` be measurable on `[0, ∞)` and bounded on every finite interval `[0, T]`, such that
`G(s) = ∫_{0}^{∞} e^{-st} β(t) dt` converges for `Re s > 0`.
Suppose there exist `p : ℕ`, `l > 0`, and `γ : ℝ → ℝ` continuous and non-decreasing on `[0, l]`
and strictly positive on `(0, l]`, such that:
1. `∫_{0}^{l} log (1 / γ u) du` converges, and
2. `t^{p+1} β(t) ∫_{0}^{l} e^{-tu} γ(u) du → 1` as `t → +∞`.

Suppose further that there exists `A > 0` such that `F(s) = f(s) - A G(s - a)` satisfies:
1. For every `y ≠ 0`, `F^{(p)}(s)` tends to a finite limit as `s → a + i y` within `Re s > a`.
2. There exist `T ∈ (0, l]` and `ψ : ℝ → ℝ` positive and non-increasing on `(0, T]` with
   `∫_{0}^{T} ψ(t) dt < ∞` and `∫_{0}^{T} ψ(t) log (1 / γ t) dt < ∞`, such that
   `F^{(p)}(a + s) = O(ψ(|s|) / γ(|s|))` as `s → 0` within `Re s > 0`.

Then `α(t) ~ A e^{a t} β(t)` as `t → +∞`, i.e., `α(t) / (A e^{a t} β(t)) → 1`.
-/

namespace OMA.S_mo_398287

open Filter MeasureTheory Asymptotics

/-- The complex Laplace transform `∫_{0}^{∞} e^{-s t} φ(t) dt` of a real-valued function `φ`. -/
noncomputable def laplace (φ : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ici (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (φ t : ℂ)

/-- Delange's Tauberian Theorem (Theorem I, Ann. Sci. É.N.S. 71 (1954), pp. 213–214). -/
theorem main :
    ∀ (a A l : ℝ) (p : ℕ) (α β γ : ℝ → ℝ),
      0 < a →
      0 < A →
      0 < l →
      MonotoneOn α (Set.Ici 0) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ α t) →
      (∀ s : ℂ, a < s.re →
        IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (α t : ℂ)) (Set.Ici 0)) →
      AEStronglyMeasurable β (volume.restrict (Set.Ici 0)) →
      (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, |β t| ≤ C) →
      (∀ s : ℂ, 0 < s.re →
        IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (β t : ℂ)) (Set.Ici 0)) →
      ContinuousOn γ (Set.Icc 0 l) →
      MonotoneOn γ (Set.Icc 0 l) →
      (∀ u ∈ Set.Ioc 0 l, 0 < γ u) →
      IntegrableOn (fun u : ℝ => Real.log (1 / γ u)) (Set.Ioc 0 l) →
      Tendsto (fun t : ℝ => t ^ (p + 1) * β t * ∫ u in (0 : ℝ)..l, Real.exp (-t * u) * γ u)
        atTop (nhds 1) →
      (∀ y : ℝ, y ≠ 0 →
        ∃ L : ℂ,
          Tendsto
            (iteratedDeriv p (fun s : ℂ => laplace α s - (A : ℂ) * laplace β (s - (a : ℂ))))
            (nhdsWithin ((a : ℂ) + (y : ℂ) * Complex.I) {s : ℂ | a < s.re})
            (nhds L)) →
      (∃ (T : ℝ) (ψ : ℝ → ℝ),
        0 < T ∧ T ≤ l ∧
        (∀ t ∈ Set.Ioc 0 T, 0 < ψ t) ∧
        AntitoneOn ψ (Set.Ioc 0 T) ∧
        IntegrableOn ψ (Set.Ioc 0 T) ∧
        IntegrableOn (fun t : ℝ => ψ t * Real.log (1 / γ t)) (Set.Ioc 0 T) ∧
        (fun s : ℂ =>
          iteratedDeriv p (fun z : ℂ => laplace α z - (A : ℂ) * laplace β (z - (a : ℂ)))
            ((a : ℂ) + s))
          =O[nhdsWithin 0 {s : ℂ | 0 < s.re}]
          (fun s : ℂ => ψ ‖s‖ / γ ‖s‖)) →
      Tendsto (fun t : ℝ => α t / (A * Real.exp (a * t) * β t)) atTop (nhds 1) := by
  sorry

end OMA.S_mo_398287
