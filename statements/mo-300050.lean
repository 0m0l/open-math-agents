import Mathlib

/-!
# MathOverflow 300050: Finitely generated submodules of projectives lie inside f. g. projectives?

Source: https://mathoverflow.net/questions/300050
Credit: @YevhenDiachenko0

The title question, asked for an arbitrary (not necessarily commutative) ring `R`: if `M` is a finitely
generated submodule of a projective `R`-module `P`, is there a finitely generated projective submodule
`P'` with `M ⊆ P' ⊆ P`?  (The post recalls positive results, says that one should expect failure in general,
and then asks, open-endedly, for criteria; we state the yes/no question itself, for all rings.)
Conventions: modules are left modules, as in Mathlib; `P' ⊆ P` is a submodule of `P`, finitely generated
as a submodule and projective as a module.
-/

namespace OMA.S_mo_300050

theorem main : ∀ (R : Type) [Ring R] (P : Type) [AddCommGroup P] [Module R P],
    Module.Projective R P → ∀ M : Submodule R P, M.FG →
    ∃ P' : Submodule R P, P'.FG ∧ Module.Projective R P' ∧ M ≤ P' := by
  sorry

end OMA.S_mo_300050
