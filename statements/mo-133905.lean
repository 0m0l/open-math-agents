import Mathlib

/-!
# Rank 2 algebras over Z/p^n with invertible discriminant are determined by their reduction mod p
Source: https://mathoverflow.net/questions/133905
The asker wants a proof of Serre's remark that a commutative algebra A over Z/p^n which is free of
rank 2 and has invertible discriminant is completely determined by A/pA (which is either
F_p x F_p or F_{p^2}).  Precisely: if A and B are two such algebras (each has a Z/p^n-basis
of two elements whose discriminant is a unit) and A/pA and B/pB are isomorphic as rings, then
A and B are isomorphic as Z/p^n-algebras.
-/

namespace OMA.S_mo_133905

theorem main : ∀ (p n : ℕ) [Fact p.Prime], 0 < n →
    ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra (ZMod (p ^ n)) A]
      [Algebra (ZMod (p ^ n)) B],
    (∃ b : Module.Basis (Fin 2) (ZMod (p ^ n)) A, IsUnit (Algebra.discr (ZMod (p ^ n)) b)) →
    (∃ b : Module.Basis (Fin 2) (ZMod (p ^ n)) B, IsUnit (Algebra.discr (ZMod (p ^ n)) b)) →
    ((A ⧸ Ideal.span {(p : A)}) ≃+* (B ⧸ Ideal.span {(p : B)})) →
    Nonempty (A ≃ₐ[ZMod (p ^ n)] B) := by
  sorry

end OMA.S_mo_133905
