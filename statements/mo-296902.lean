import Mathlib

/-!
# The Hahn-Banach theorem with a sublinear bound

The question asks for amenable groups without explicit Følner sets, noting that the only known proof
that an invariant mean gives Følner sets invokes the Hahn-Banach theorem or something similar.
Formalized here: the Hahn-Banach theorem in its dominated-extension form over the reals: a linear
functional on a subspace dominated by a sublinear functional `N` extends to the whole space, still
dominated by `N`.

Source: https://mathoverflow.net/questions/296902
-/

namespace OMA.S_mo_296902

theorem main : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (f : E →ₗ.[ℝ] ℝ) (N : E → ℝ),
    (∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) → (∀ x y, N (x + y) ≤ N x + N y) →
    (∀ x : f.domain, f x ≤ N x) →
    ∃ g : E →ₗ[ℝ] ℝ, (∀ x : f.domain, g x = f x) ∧ ∀ x, g x ≤ N x := by
  sorry

end OMA.S_mo_296902
