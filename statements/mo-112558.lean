import Mathlib

/-!
Source: https://mathoverflow.net/questions/112558
Credit: @Kay0k1

One-variable polynomial algebra k[x], constant Hilbert polynomial r. Model a graded module by its pieces and multiplication by x. Given eventual surjectivity (generation in bounded degrees) and eventual dimension r, the entire tail is isomorphic to the constant rank r tower with identity transitions. Thus a single model suffices modulo finite initial pieces, even without semistability. The graded-module inputs are expressed directly as tower conditions.
-/

namespace OMA.S_mo_112558

theorem main :
    ∀ (k : Type) [Field k] (M : ℕ → Type) [∀ i, AddCommGroup (M i)]
      [∀ i, Module k (M i)] [∀ i, FiniteDimensional k (M i)]
      (x : ∀ i, M i →ₗ[k] M (i+1)) (r N : ℕ),
      (∀ i ≥ N, Function.Surjective (x i)) → (∀ i ≥ N, Module.finrank k (M i) = r) →
      ∃ e : ∀ j : ℕ, (Fin r → k) ≃ₗ[k] M (N+j),
        ∀ j v, x (N+j) (e j v) = e (j+1) v := by
  sorry

end OMA.S_mo_112558
