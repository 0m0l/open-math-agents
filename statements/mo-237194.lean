import Mathlib

/-!
# A bialgebra deformation mod h^(n+1) of a Hopf algebra is a Hopf algebra
Source: https://mathoverflow.net/questions/237194

A deformation mod `h^(n+1)` of a Hopf algebra `A` over `k` is a bialgebra `B` over the truncated
polynomial ring `R = k[h]/(h^(n+1))` whose reduction modulo `h` is the Hopf algebra `A`.
The asker wonders whether such a `B` is automatically a Hopf algebra (it is known for formal
deformations over `k[[h]]`).

Claim: let `B` be a bialgebra over `R = k[h]/(h^(n+1))` and suppose its reduction modulo `h` has an
antipode, in the form of an `R`-linear map `S0 : B -> B` satisfying both antipode axioms modulo
`h B` (this is what an antipode of `B/hB = A` lifted to `B` gives; such a lift always exists when `B`
is a deformation, i.e. free over `R`). Then `B` has an honest antipode: an `R`-linear `S` satisfying
both antipode axioms exactly, i.e. `B` is a Hopf algebra.
-/

namespace OMA.S_mo_237194

open Polynomial Coalgebra

/-- The truncated polynomial ring `k[h]/(h^(n+1))`. -/
abbrev Trunc (k : Type) [CommRing k] (n : ℕ) : Type := k[X] ⧸ Ideal.span {(X : k[X]) ^ (n + 1)}

/-- The ideal `(h)` of the truncated polynomial ring. -/
noncomputable def hIdeal (k : Type) [CommRing k] (n : ℕ) : Ideal (Trunc k n) :=
  Ideal.span {Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ (n + 1)}) X}

theorem main : ∀ (k : Type) [CommRing k] (n : ℕ) (B : Type) [Ring B]
    [Bialgebra (Trunc k n) B] (S0 : B →ₗ[Trunc k n] B),
    (∀ b : B, LinearMap.mul' (Trunc k n) B (S0.rTensor B (comul (R := Trunc k n) b))
        - algebraMap (Trunc k n) B (counit (R := Trunc k n) b)
        ∈ hIdeal k n • (⊤ : Submodule (Trunc k n) B)) →
    (∀ b : B, LinearMap.mul' (Trunc k n) B (S0.lTensor B (comul (R := Trunc k n) b))
        - algebraMap (Trunc k n) B (counit (R := Trunc k n) b)
        ∈ hIdeal k n • (⊤ : Submodule (Trunc k n) B)) →
    ∃ S : B →ₗ[Trunc k n] B,
      (∀ b : B, LinearMap.mul' (Trunc k n) B (S.rTensor B (comul (R := Trunc k n) b))
          = algebraMap (Trunc k n) B (counit (R := Trunc k n) b)) ∧
      (∀ b : B, LinearMap.mul' (Trunc k n) B (S.lTensor B (comul (R := Trunc k n) b))
          = algebraMap (Trunc k n) B (counit (R := Trunc k n) b)) := by
  sorry

end OMA.S_mo_237194
