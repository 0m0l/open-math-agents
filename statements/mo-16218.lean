import Mathlib
/-! # What can I say for free about a module with dominant dimension 2?

Source: https://mathoverflow.net/questions/16218

In addition to cyclicity over the endomorphism ring, there is a projectivity
criterion: over that ring, T is projective exactly when the given inclusion
of A splits, or equivalently when the regular A-module is a summand of a
finite power of T (the usual generator condition). The result does not
require finite dimensionality. The copresentation is exact at A and T.
-/
namespace OMA.S_mo_16218
universe u

theorem main :
    ∀ (A : Type*) [Ring A]
    (T : Type u) [AddCommGroup T] [Module A T]
    (i : A →ₗ[A] T) (m : ℕ) (d : T →ₗ[A] (Fin m → T)),
    Function.Injective i → LinearMap.range i = LinearMap.ker d →
    (∀ (S : Type u) [AddCommGroup S] [Module A S],
      ∀ (j : S →ₗ[A] T) (p : T →ₗ[A] S),
      p.comp j = LinearMap.id →
      ∀ f : A →ₗ[A] S, ∃ g : T →ₗ[A] S, g.comp i = f) →
    (∀ t : T, ∃ g : Module.End A T, g (i 1) = t) ∧
    (Module.Projective (Module.End A T) T ↔
      ∃ r : T →ₗ[A] A, r.comp i = LinearMap.id) ∧
    (Module.Projective (Module.End A T) T ↔
      ∃ (n : ℕ) (j : A →ₗ[A] (Fin n → T)) (p : (Fin n → T) →ₗ[A] A),
        p.comp j = LinearMap.id) := by sorry

end OMA.S_mo_16218
