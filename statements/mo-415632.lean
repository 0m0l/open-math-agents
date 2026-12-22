import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Double dual of non-reflexive modules vs usual modules over a normal domain

Source: https://mathoverflow.net/questions/415632

We formalize the commutative-algebraic counterexample principle highlighted in
the answer: even over a regular normal Cohen-Macaulay domain (here a UFD
integral domain `R`), a finitely generated torsion-free `R`-module `M` can
satisfy `Hom_R(M, R) ≃ₗ[R] Hom_R(M**, R)` while `M` is not isomorphic to its
double dual `M**`.
-/

namespace OMA.S_mo_415632

theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : UniqueFactorizationMonoid R)
      (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧
      Module.IsTorsionFree R M ∧
      Nonempty (Module.Dual R M ≃ₗ[R] Module.Dual R (Module.Dual R (Module.Dual R M))) ∧
      IsEmpty (M ≃ₗ[R] Module.Dual R (Module.Dual R M)) := by
  sorry

end OMA.S_mo_415632
