import Mathlib

/-!
# Testing that a finite group scheme is killed by an integer on Artinian local base changes
Source: https://mathoverflow.net/questions/351330

The asker reads Schoof's reduction of the question whether every finite locally free group
scheme is killed by its order to the case of a local Artin base ring, and asks why one may
assume the base is the spectrum of a local ring, and why Krull's theorem lets one pass from a
local Noetherian base to local Artin bases.

Here an affine group scheme `G = Spec H` over a commutative ring `R` is a commutative Hopf
`R`-algebra `H`; its points with values in a commutative `R`-algebra `C` form the group
`H →ₐ[R] C` under convolution (Mathlib: `WithConv`), and `G` is killed by `n` exactly when the
`n`-th convolution power of the identity of `H` (the comorphism of `g ↦ gⁿ`) is the identity
element `η ∘ ε` (the comorphism of `g ↦ 1`).

Claim (the two reduction steps for a Noetherian base): let `R` be a Noetherian ring and `H` a
Hopf algebra over `R` that is finite as an `R`-module. Then `G` is killed by `n` if and only if
for every maximal ideal `m` of `R` and every `k ≥ 1` the base change of `G` to the local Artin
ring `R ⧸ m ^ k` is killed by `n` (the direction from `G` to its base changes is the easy one).
The proof combines the compatibility of convolution with base change, the identification `(R ⧸ m ^ k) ⊗ H = H ⧸ m ^ k H`, Krull's intersection theorem
`x ∈ ⋂ₖ mᵏ H → (1 - r) x = 0` for some `r ∈ m`, and the fact that an element killed by an ideal not
contained in any maximal ideal is zero (the local-global step). Applied with `n` the order (the
rank, which base change preserves), this is the reduction of Schoof's first question to local
Artin bases, for Noetherian bases. Scope: the remaining step of the reduction, passing from an
arbitrary base to a Noetherian one by descending the structure constants of a free Hopf algebra
to the finitely generated subring they generate, is not part of this statement.
-/

namespace OMA.S_mo_351330

open WithConv
open scoped TensorProduct

theorem main :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (H : Type) [CommRing H] [HopfAlgebra R H]
      [Module.Finite R H] (n : ℕ),
      toConv (AlgHom.id R H) ^ n = 1 ↔
        ∀ (m : Ideal R), m.IsMaximal → ∀ k : ℕ, 0 < k →
          toConv (AlgHom.id (R ⧸ m ^ k) ((R ⧸ m ^ k) ⊗[R] H)) ^ n = 1 := by
  sorry

end OMA.S_mo_351330
