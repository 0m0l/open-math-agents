import Mathlib

namespace OMA.S_mo_372863

/-- In non-semisimple representation theory, the head and socle of a module are not
interchangeable: there exist a ring `R`, an `R`-module `M`, and a simple `R`-module `S`
such that `S` is a quotient of `M` (so `S` appears in the head of `M`), yet every
`R`-linear map `S →ₗ[R] M` is zero (so `S` does not appear in the socle of `M`). -/
theorem main :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M)
      (S : Type) (_ : AddCommGroup S) (_ : Module R S),
      IsSimpleModule R S ∧
      (∃ f : M →ₗ[R] S, Function.Surjective f) ∧
      (∀ g : S →ₗ[R] M, g = 0) := by
  sorry

end OMA.S_mo_372863
