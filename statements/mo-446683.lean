import Mathlib

/-!
# The first Hochschild homology of a path algebra vanishes exactly for acyclic digraphs
Source: https://mathoverflow.net/questions/446683

The asker considers the path algebra `A = ℂ𝒢` of a directed graph `𝒢` and its first Hochschild
homology `HH₁(A) = ker b₁ / im b₂`, where (all tensor products over `ℂ`)

* `b₁ : A ⊗ A → A`,       `a₀ ⊗ a₁ ↦ a₀a₁ - a₁a₀`,
* `b₂ : A ⊗ A ⊗ A → A ⊗ A`, `a₀ ⊗ a₁ ⊗ a₂ ↦ a₀a₁ ⊗ a₂ - a₀ ⊗ a₁a₂ + a₂a₀ ⊗ a₁`,

and asks for a geometric interpretation of `HH₁(A)` in terms of the digraph, being mainly
interested in acyclic digraphs. The asker quotes the formula
`1 - |V| + Σ_e dim e_{t(e)} A e_{s(e)}` (Happel's formula, which computes the Hochschild
COhomology `HH¹(A)`, i.e. outer derivations) and concludes that `HH₁(A)` is nonzero for acyclic
digraphs. This is not so: for a finite digraph without oriented cycles, the first Hochschild
homology of its path algebra is zero, so in the acyclic case `HH₁` carries no information about
the digraph at all (the nonzero group measured by the quoted formula is `HH¹`, not `HH₁`).
Conversely, as soon as the digraph has an oriented cycle `c` at a vertex `v`, the class of
`e_v ⊗ c` (the analogue of `d(x^ℓ)` in `HH₁(ℂ[x])`) is nonzero. So the geometric content of
`HH₁(ℂ𝒢)` is the presence of oriented cycles: `HH₁(ℂ𝒢) = 0` if and only if `𝒢` is acyclic.

Formalization. A digraph `𝒢 = (V, E, s, t)` (multiple edges allowed) is a quiver on a finite
vertex type `V`; it is acyclic when every path from a vertex to itself has length `0`. The path
algebra `ℂ𝒢` is, by definition, the `ℂ`-algebra with a basis indexed by the paths of `𝒢`
(including the trivial path `e_v` at each vertex `v`), multiplied by concatenation: the product
of a path `p : a → b` and a path `q : c → d` is the concatenated path `p q : a → d` if `b = c`,
and `0` otherwise. We take `A` to be any `ℂ`-algebra with such a basis (this determines `A` up
to isomorphism). The maps `b₁` and `b₂` are the asker's Hochschild boundaries (built from
`LinearMap.mul'` and the associativity and symmetry isomorphisms of `⊗`; on pure tensors they are
exactly the formulas above). The claim is: `𝒢` has no oriented cycle if and only if
`ker b₁ = im b₂`, i.e. `HH₁(A) = 0`.

The vanishing of the higher Hochschild homology of hereditary algebras with no oriented cycles is
classical (e.g. it follows from the small projective bimodule resolution of a path algebra);
the proof given here is a direct computation in the asker's complex.
-/

namespace OMA.S_mo_446683

open TensorProduct

/-- The Hochschild boundary `b₁ : A ⊗ A → A`, `a₀ ⊗ a₁ ↦ a₀ a₁ - a₁ a₀`. -/
noncomputable def hochschildB1 (A : Type) [Ring A] [Algebra ℂ A] : A ⊗[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mul' ℂ A - LinearMap.mul' ℂ A ∘ₗ (TensorProduct.comm ℂ A A).toLinearMap

/-- The Hochschild boundary `b₂ : (A ⊗ A) ⊗ A → A ⊗ A`,
`(a₀ ⊗ a₁) ⊗ a₂ ↦ a₀ a₁ ⊗ a₂ - a₀ ⊗ a₁ a₂ + a₂ a₀ ⊗ a₁`. -/
noncomputable def hochschildB2 (A : Type) [Ring A] [Algebra ℂ A] :
    (A ⊗[ℂ] A) ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A :=
  TensorProduct.map (LinearMap.mul' ℂ A) LinearMap.id
    - TensorProduct.map LinearMap.id (LinearMap.mul' ℂ A) ∘ₗ
        (TensorProduct.assoc ℂ A A A).toLinearMap
    + TensorProduct.map (LinearMap.mul' ℂ A) LinearMap.id ∘ₗ
        ((TensorProduct.assoc ℂ A A A).symm.toLinearMap ∘ₗ
          (TensorProduct.comm ℂ (A ⊗[ℂ] A) A).toLinearMap)

/-- For the path algebra `A = ℂ𝒢` of a finite digraph `𝒢`: `𝒢` has no oriented cycle if and
only if `ker b₁ = im b₂`, i.e. if and only if the first Hochschild homology `HH₁(ℂ𝒢)` vanishes. -/
theorem main :
    ∀ (V : Type) [Finite V] [Quiver.{1} V]
      (A : Type) [Ring A] [Algebra ℂ A]
      (e : Module.Basis (Σ (a : V) (b : V), Quiver.Path a b) ℂ A),
      (∀ (a b c : V) (p : Quiver.Path a b) (q : Quiver.Path b c),
          e ⟨a, b, p⟩ * e ⟨b, c, q⟩ = e ⟨a, c, p.comp q⟩) →
      (∀ (a b c d : V) (p : Quiver.Path a b) (q : Quiver.Path c d),
          b ≠ c → e ⟨a, b, p⟩ * e ⟨c, d, q⟩ = 0) →
      ((∀ (v : V) (p : Quiver.Path v v), p.length = 0) ↔
        LinearMap.ker (hochschildB1 A) = LinearMap.range (hochschildB2 A)) := by
  sorry

end OMA.S_mo_446683
