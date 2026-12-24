import Mathlib

/-! # Algebras which admit tensor calculus and (pseudo-)Riemannian geometry

Source: https://mathoverflow.net/questions/423121

A family of examples: polynomial algebras over a field in arbitrarily many
(finitely many) variables. No restriction on the characteristic is needed.
-/
namespace OMA.S_mo_423121

theorem main : ∀ (k : Type*) [Field k] (n : ℕ),
    let A := MvPolynomial (Fin n) k
    Module.Finite A (Derivation k A A) ∧ Module.Projective A (Derivation k A A) := by sorry

end OMA.S_mo_423121
