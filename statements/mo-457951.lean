import Mathlib

/-!
# Infinite-dimensional Stein's lemma

Source: https://mathoverflow.net/questions/457951

We formalize the centered Novikov–Furutsu identity given in the answer, on the time
interval [0,1]. A centered Gaussian law on the Banach space of continuous paths
represents the process, and evaluation at time `t` represents `X_t`.
Let `g` be a bounded continuously Fréchet differentiable functional with bounded
derivative. Suppose its Fréchet derivative admits a bounded continuous density `k`
with respect to Lebesgue measure on the time interval:
`Dg(x)[h] = ∫ s, k(x,s) * h(s)` for every path `h`.
Then `E[X_t * g(X)] = ∫ s, Cov(X_t,X_s) * E[k(X,s)]` for every `t`.
-/

namespace OMA.S_mo_457951

open MeasureTheory ProbabilityTheory
open scoped unitInterval

abbrev Path := C(I, ℝ)

instance : MeasurableSpace Path := borel Path

instance : BorelSpace Path := ⟨rfl⟩

theorem main : ∀ (μ : Measure Path) [IsGaussian μ]
    (hcenter : (∫ x, x ∂μ) = 0)
    (g : Path → ℝ) (hg : ContDiff ℝ 1 g)
    (k : Path × I → ℝ) (hk : Continuous k)
    (B : ℝ) (hB : 0 ≤ B)
    (hgB : ∀ x, ‖g x‖ ≤ B)
    (hDB : ∀ x, ‖fderiv ℝ g x‖ ≤ B)
    (hkB : ∀ p, ‖k p‖ ≤ B)
    (hdensity : ∀ x h, fderiv ℝ g x h = ∫ s : I, k (x, s) * h s)
    (t : I),
    (∫ x, x t * g x ∂μ) =
      ∫ s : I, covariance (fun x : Path ↦ x t) (fun x : Path ↦ x s) μ *
        (∫ x, k (x, s) ∂μ) := by
  sorry

end OMA.S_mo_457951
