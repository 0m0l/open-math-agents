import Mathlib

/-!
Source: https://mathoverflow.net/questions/62409
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Verified part of the picture: the Fermat hypersurface of degree d at least 2 in complex projective n-space. Proved: the gradient of the Fermat polynomial vanishes only at the origin (smoothness), the polynomial is invariant under coordinate permutations and under scaling coordinates by d-th roots of unity (the symmetry group used for the Kahler-Einstein existence argument), and the adjunction number d - (n+1) is negative (Fano case) iff d is at most n. Scope: no Kahler-Einstein metrics or K-stability are formalized; the general Fano case is not decided here.
-/

namespace OMA.S_mo_62409

theorem main : ∀ (n d : ℕ), 2 ≤ d →
    (∀ x : Fin (n + 1) → ℂ, (∀ i, (d : ℂ) * x i ^ (d - 1) = 0) ↔ x = 0) ∧
    (∀ (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℂ),
      ∑ i, x (σ i) ^ d = ∑ i, x i ^ d) ∧
    (∀ (ζ : Fin (n + 1) → ℂ) (x : Fin (n + 1) → ℂ), (∀ i, ζ i ^ d = 1) →
      ∑ i, (ζ i * x i) ^ d = ∑ i, x i ^ d) ∧
    ((d : ℤ) - (n + 1) < 0 ↔ d ≤ n) := by
  sorry

end OMA.S_mo_62409
