import Mathlib

/-!
# Commutative noetherian rings whose indecomposable finitely generated modules are all projective or injective
Source: https://mathoverflow.net/questions/458416
The asker wants a classification of (semiperfect) noetherian rings A such that every indecomposable
finitely generated A-module is projective or injective; for finite-dimensional algebras over an
algebraically closed field the answer is a short list (K, and path algebras of type A2 and of
type A3 with alternating orientation), which includes non-semisimple hereditary algebras.
The claim below settles the commutative case completely (commutative noetherian rings, which
covers commutative semiperfect noetherian rings): such a ring has the property if and only if it is
semisimple, i.e. a finite product of fields. In particular among commutative rings only the
K case of the asker's list occurs.
-/

universe u

namespace OMA.S_mo_458416

/-- A module is indecomposable when it is nonzero and has no nontrivial direct sum decomposition. -/
def IsIndecomposableModule (A : Type u) [CommRing A] (M : Type u) [AddCommGroup M] [Module A M] :
    Prop :=
  Nontrivial M ∧ ∀ p q : Submodule A M, IsCompl p q → p = ⊥ ∨ q = ⊥

theorem main : ∀ (A : Type u) [CommRing A] [IsNoetherianRing A],
    (∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
        IsIndecomposableModule A M → Module.Projective A M ∨ Module.Injective A M) ↔
      IsSemisimpleRing A := by
  sorry

end OMA.S_mo_458416
