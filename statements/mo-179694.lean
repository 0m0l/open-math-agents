import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Submodule embeddable in a finitely generated module

Source: https://mathoverflow.net/questions/179694, question body: for a commutative ring `A`
(not necessarily Noetherian), the `A`-modules isomorphic to an `A`-submodule of a finitely
generated `A`-module "form a fairly good class of `A`-modules, e.g., it is closed by sub and
quotient modules, and by direct sum".
Credit: @yhay81

Conventions: `SubFG A M` says that `M` admits an injective `A`-linear map into a finitely
generated `A`-module `F` (`Module.Finite A F`), i.e. `M` is isomorphic to a submodule of `F`.
Submodules are Mathlib's `Submodule A M`, quotients `M ⧸ N`, and the direct sum of two modules
is the product `M × M'` (finite direct sums follow by induction). Modules live in `Type`.

Stated: the three closure properties named in the question (sub, quotient, direct sum). Not
stated: the question itself, which asks for an established name for this class.
-/

namespace OMA.S_mo_179694

/-- `M` is isomorphic to a submodule of a finitely generated `A`-module. -/
def SubFG (A : Type) [CommRing A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F) (_ : Module A F), Module.Finite A F ∧
    ∃ f : M →ₗ[A] F, Function.Injective f

/-- The class `SubFG A` is closed under submodules, quotients and direct sums. -/
theorem main :
    ∀ (A : Type) [CommRing A] (M M' : Type) [AddCommGroup M] [Module A M] [AddCommGroup M']
      [Module A M'], SubFG A M →
        (∀ N : Submodule A M, SubFG A N ∧ SubFG A (M ⧸ N)) ∧ (SubFG A M' → SubFG A (M × M')) := by
  sorry

end OMA.S_mo_179694
