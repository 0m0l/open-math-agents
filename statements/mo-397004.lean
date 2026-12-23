import Mathlib

/-!
# Length of curves on convex hypersurfaces

Source: https://mathoverflow.net/questions/397004 (asv, 7 July 2021).
Credit: @Andyi955

Let `γ : [a, b] → ℝⁿ` be a smooth (`C^∞`) curve, and let `f_i : ℝⁿ → ℝ` be a sequence of convex
functions converging uniformly on compact subsets of `ℝⁿ` to a function `f : ℝⁿ → ℝ`. Let
`γ̂(t) = (γ(t), f(γ(t))) ∈ ℝⁿ⁺¹` and `γ̂_i(t) = (γ(t), f_i(γ(t))) ∈ ℝⁿ⁺¹` be the lifts of `γ` to
the graphs of `f` and `f_i` in Euclidean space `ℝⁿ⁺¹`.

The question asks whether the arc lengths of `γ̂_i` on `[a, b]` converge to the arc length of `γ̂`
on `[a, b]`. Here `ℝⁿ` and `ℝⁿ⁺¹` are modeled as `EuclideanSpace ℝ (Fin n)` and
`EuclideanSpace ℝ (Fin (n + 1))` with the standard Euclidean metric, and arc length on `[a, b]` is
modeled by the total variation `eVariationOn` on `Set.Icc a b`.
-/

namespace OMA.S_mo_397004

open scoped ContDiff Topology

/-- The lift `t ↦ (γ t, f (γ t))` of a curve `γ : ℝ → ℝⁿ` to the graph of `f : ℝⁿ → ℝ` in
Euclidean space `ℝⁿ⁺¹`, appending `f (γ t)` as the last coordinate. -/
def lift {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp (γ t)) (f (γ t)))

/-- If `γ` is smooth on `[a, b]` (`a ≤ b`) and `fSeq` is a sequence of convex functions on `ℝⁿ`
converging uniformly on compact subsets to `f`, then the arc lengths of the lifted curves
`lift γ (fSeq i)` on `[a, b]` converge to the arc length of `lift γ f` on `[a, b]`. -/
theorem main :
    ∀ (n : ℕ) (a b : ℝ), a ≤ b →
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n)), ContDiffOn ℝ ∞ γ (Set.Icc a b) →
      ∀ (fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ i : ℕ, ConvexOn ℝ Set.univ (fSeq i)) →
        (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
          TendstoUniformlyOn fSeq f Filter.atTop K) →
        Filter.Tendsto
          (fun i => eVariationOn (lift γ (fSeq i)) (Set.Icc a b))
          Filter.atTop
          (𝓝 (eVariationOn (lift γ f) (Set.Icc a b))) := by
  sorry

end OMA.S_mo_397004
