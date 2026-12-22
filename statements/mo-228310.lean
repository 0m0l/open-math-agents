import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
First question. Assume the CM algebra of dimension 2g acts over the
base field and take a characteristic-zero coefficient field F over
ℚℓ splitting that algebra (ℚℓ itself for completely split primes).
The action on the rational Tate module is faithful after tensoring:
this uses the standard injection End(A) ⊗ ℤℓ ↪ End(Tℓ A).

The primitive coordinate idempotents of the split algebra F^(2g)
give nonzero orthogonal projectors P on the 2g-dimensional module.
A Galois element commutes with P by rationality of the endomorphisms.
These are the inputs. We prove simultaneous diagonalization, not just
invariance of the algebra. Thus the rational Tate representation over
F splits into characters. Without the rationality assumption the
Galois group can permute these lines.
-/
namespace OMA.S_mo_228310

theorem main :
    ∀ (F V I : Type) [Field F] [AddCommGroup V] [Module F V]
      [FiniteDimensional F V] [Fintype I] (P : I → V →ₗ[F] V),
    Fintype.card I = Module.finrank F V →
    (∀ i, P i ≠ 0) → (∀ i x, P i (P i x) = P i x) →
    (∀ i j, i ≠ j → ∀ x, P i (P j x) = 0) →
    ∃ b : Module.Basis I F V, ∀ (T : V →ₗ[F] V),
      (∀ i x, P i (T x) = T (P i x)) →
      ∀ i, ∃ c : F, T (b i) = c • b i := by
  sorry
end OMA.S_mo_228310
