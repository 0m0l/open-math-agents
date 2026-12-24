import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
Source: https://mathoverflow.net/questions/468667
Credit: @Kay0k1

Finite covering case of injectivity with rational sheaf coefficients.
Use cellular cochains in two consecutive degrees. A and B index cells,
V and W are coefficient stalks, and D records all signed incidence maps
(including parallel transport). Each incidence lifts by a permutation of
the sheets; even the permutations at different incidences need not agree.
Zero incidences may use any permutation. The downstairs cells and the
nonempty sheet set are finite. No trivialization of the coefficient system
across cells is required.

An arbitrary cochain pulls back to a coboundary iff it is a coboundary.
Thus in particular the map is injective on cocycles modulo boundaries.
This is a cochain result for cellular covering presentations, not a
comparison theorem with Betti cohomology or a treatment of ramified maps.
-/
namespace OMA.S_mo_468667

open scoped BigOperators

theorem main :
    ∀ (A B S : Type) [Fintype A] [Fintype S] [Nonempty S]
      (V : A → Type) (W : B → Type)
      [∀ a, AddCommGroup (V a)] [∀ a, Module ℚ (V a)]
      [∀ b, AddCommGroup (W b)] [∀ b, Module ℚ (W b)]
      (D : ∀ b a, V a →ₗ[ℚ] W b) (σ : B → A → Equiv.Perm S)
      (z : ∀ b, W b),
      (∃ u : ∀ a, S → V a, ∀ b s, ∑ a, D b a (u a (σ b a s)) = z b) ↔
      ∃ v : ∀ a, V a, ∀ b, ∑ a, D b a (v a) = z b := by
  sorry

end OMA.S_mo_468667
