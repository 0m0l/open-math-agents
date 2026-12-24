import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
Source: https://mathoverflow.net/questions/372284
Credit: @Kay0k1

Algebraic spherical-vector mechanism, over an arbitrary field. Work in
the embedded representation V, with the acting operator D (in applications
the normalized Casimir on smooth vectors). If K fixes exactly a line,
every equivariant endomorphism acts by one scalar on the full cyclic span.
For an algebraically irreducible representation that span is everything.
Conversely every nonzero spherical eigenvector in this representation
generates exactly the same subspace and has the same eigenvalue.

The analytic assertions that a spherical irreducible has multiplicity one,
that the Casimir preserves the smooth model and induces the Laplacian,
and passage to Hilbert closures are not part of this result. No action of
G on the double quotient is assumed.
-/

namespace OMA.S_mo_372284

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]

def Fixed (ρ : G →* (V ≃ₗ[F] V)) (K : Subgroup G) (v : V) : Prop :=
  ∀ k ∈ K, ρ k v = v

def cyclic (ρ : G →* (V ≃ₗ[F] V)) (v : V) : Submodule F V :=
  Submodule.span F (Set.range fun g => ρ g v)

def SimpleAction (ρ : G →* (V ≃ₗ[F] V)) : Prop :=
  ∀ W : Submodule F V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W ≠ ⊥ → W = ⊤

theorem main :
    ∀ (F G V : Type) [Field F] [Group G] [AddCommGroup V] [Module F V]
      (ρ : G →* (V ≃ₗ[F] V)) (K : Subgroup G) (D : V →ₗ[F] V)
      (v : V), v ≠ 0 → Fixed ρ K v →
      (∀ w, Fixed ρ K w → ∃ c : F, w = c • v) →
      (∀ g x, D (ρ g x) = ρ g (D x)) →
      ∃ c : F, (∀ x ∈ cyclic ρ v, D x = c • x) ∧
        (∀ w, w ≠ 0 → Fixed ρ K w → cyclic ρ w = cyclic ρ v ∧
          ∀ b : F, D w = b • w ↔ b = c) ∧
        (SimpleAction ρ → cyclic ρ v = ⊤) := by
  sorry

end OMA.S_mo_372284
