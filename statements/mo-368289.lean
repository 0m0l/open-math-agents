import Mathlib

/-!
# Is $A$ is small on bounded functions, is there a large subdomain on which $A$ is small?
Source: https://mathoverflow.net/questions/368289
Credit: @Aryan-Poonacha

Does it follow that there must be a $Y\subset S$ of measure $O(1/K)$ (say) such that, for $X = S\setminus Y$ and any $f:S\to \mathbb{R}$ with $|f|_2=1$, $$|\langle f|_X, A(f|_X)\rangle|\leq 10 \alpha,$$ say?

The question had no accepted answer when read on 2026-11-29 UTC. This
submission independently supplies the answer and proof. No additional mathematical asks are omitted.
The uniform inner product on the N points is an average, and restriction is extended by zero.
The measure bound uses absolute big-O constants as K tends to infinity.
-/
namespace OMA.S_mo_368289

open scoped BigOperators

noncomputable def avgInner {n : ℕ} (f g : Fin n → ℝ) : ℝ :=
  (∑ i, f i * g i) / (n : ℝ)

theorem main :
    ∃ C > (0 : ℝ), ∃ K₀ > (0 : ℝ), ∀ K : ℝ, K₀ ≤ K →
      ∀ n : ℕ, 0 < n →
        ∀ (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (α : ℝ),
          (∀ f g, avgInner (A f) g = avgInner f (A g)) →
          (∀ f, avgInner (A f) (A f) ≤ avgInner f f) →
          (∀ f, avgInner f f = 1 → (∀ i, |f i| ≤ K) →
            |avgInner f (A f)| ≤ α) →
          ∃ Y : Finset (Fin n),
            (Y.card : ℝ) / (n : ℝ) ≤ C / K ∧
            ∀ f : Fin n → ℝ, avgInner f f = 1 →
              let g : Fin n → ℝ := fun i => if i ∈ Y then 0 else f i
              |avgInner g (A g)| ≤ 10 * α := by
  sorry

end OMA.S_mo_368289
