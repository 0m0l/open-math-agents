import Mathlib

/-!
# Product of matrix entry and representation

Source: https://mathoverflow.net/questions/449041

For a matrix coefficient φ(X)=ℓ(tμ(X)v), the convolution with tλ is the
compression of the tensor-product action by insertion of v and contraction
against ℓ. Given any irreducible decomposition of L(μ)⊗L(λ), the compression
becomes a sum of irreducible actions with the inclusion and projection
intertwiners on either side. Over Q(q) the usual semisimplicity of
finite-dimensional type 1 modules supplies such a decomposition. The
formula does not require any choice of a particular decomposition. A
general element of L(μ)*⊗L(μ) is handled by linearity.

We work over a field and with arbitrary finite Sweedler expansions;
the formulas then apply to each element of the quantum group. For the
right-coideal convention Δ(B)⊆B⊗U, the spherical case on B is included:
if the first factors fix v through the counit, the tensor-product action
on v⊗L(λ) is exactly the original B-action. Compression then just
multiplies by ℓ(v), which is one for a normalized coefficient.
-/

open scoped TensorProduct BigOperators

namespace OMA.S_mo_449041

variable {K U V : Type} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

abbrev End (K W : Type) [Semiring K] [AddCommMonoid W] [Module K W] := W →ₗ[K] W

def insertion (v : U) : V →ₗ[K] U ⊗[K] V := TensorProduct.mk K U V v

def contraction (ℓ : U →ₗ[K] K) : (U ⊗[K] V) →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap.comp (TensorProduct.map ℓ LinearMap.id)

def tensorAction {I : Type} [Fintype I]
    (A : I → End K U) (B : I → End K V) : End K (U ⊗[K] V) :=
  ∑ i, TensorProduct.map (A i) (B i)

def compress (ℓ : U →ₗ[K] K) (v : U) (T : End K (U ⊗[K] V)) : End K V :=
  (contraction ℓ).comp (T.comp (insertion v))

theorem main :
    ∀ {K U V I J : Type} [Field K] [AddCommGroup U] [Module K U]
      [AddCommGroup V] [Module K V] [Fintype I] [Fintype J]
      (W : J → Type) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
      (A : I → End K U) (B : I → End K V) (v : U) (ℓ : U →ₗ[K] K)
      (π : ∀ j, (U ⊗[K] V) →ₗ[K] W j) (ι : ∀ j, W j →ₗ[K] U ⊗[K] V)
      (D : ∀ j, End K (W j)),
      compress ℓ v (tensorAction A B) = ∑ i, (ℓ (A i v)) • B i ∧
      (tensorAction A B = ∑ j, (ι j).comp ((D j).comp (π j)) →
        (∑ i, (ℓ (A i v)) • B i) =
          ∑ j, ((contraction ℓ).comp (ι j)).comp ((D j).comp ((π j).comp (insertion v)))) ∧
      (∀ (ε : I → K) (b : End K V),
        (∀ i, A i v = ε i • v) → (∑ i, ε i • B i) = b →
          (tensorAction A B).comp (insertion v) = (insertion v).comp b ∧
          (∑ i, (ℓ (A i v)) • B i) = (ℓ v) • b) := by
  sorry

end OMA.S_mo_449041
