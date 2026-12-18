import Mathlib

/-!
# Cohomology of a vector bundle restricted to a first-order deformation

Source: https://mathoverflow.net/questions/122751 (cohomology of restrictions of vector bundles
to deformations), the only answer and the second comment under the question. Tensoring
`0 → 𝒪_X → 𝒪_{X'} → 𝒪_X → 0` with `E` gives the long exact sequence
`… → H^i(X, E) → H^i(X', E) → H^i(X, E) → …`; the answer concludes that `H^i(X', E) = 0`
whenever `H^i(X, E) = 0`, and that when the sequence splits,
`H^i(X', E) = H^i(X, E) ⊕ ε H^i(X, E)`.

Credit: @yhay81

Conventions. Only the linear algebra of the degree-`i` piece is stated: `A` plays `H^i(X, E)`
and `B` plays `H^i(X', E)`, vector spaces over a field `k`, with linear maps `f : A → B` and
`g : B → A` that are exact at `B` (`Function.Exact f g`, i.e. `ker g = range f`).

1. If `A = 0` (`Subsingleton A`), then `B = 0`.
2. If `A` is finite-dimensional, then so is `B`, and `dim B ≤ 2 dim A` (a bound implicit in the
   answer's sequence; stated as a side claim).
3. If moreover `f` is injective and `g` surjective (the split case of the answer, in which the
   connecting maps vanish), then `B ≅ A × A`, the shape of `H^i(X, E) ⊕ ε H^i(X, E)`.

Not stated: the geometric input (the existence of the long exact sequence for the deformation
`X'`), and the follow-up comments' guess that the connecting maps are cup product with a class
in `H^1(X, 𝒪_X)`.
-/

namespace OMA.S_mo_122751

theorem main :
    (∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      (f : A →ₗ[k] B) (g : B →ₗ[k] A), Function.Exact f g → Subsingleton A → Subsingleton B) ∧
    (∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      (f : A →ₗ[k] B) (g : B →ₗ[k] A), Function.Exact f g → FiniteDimensional k A →
        FiniteDimensional k B ∧ Module.finrank k B ≤ 2 * Module.finrank k A) ∧
    (∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      (f : A →ₗ[k] B) (g : B →ₗ[k] A), Function.Exact f g → Function.Injective f →
        Function.Surjective g → Nonempty (B ≃ₗ[k] A × A)) := by
  sorry

end OMA.S_mo_122751
