import Mathlib

/-!
# Universal cover of ladderly puntured complex plane

Source: https://mathoverflow.net/questions/308093
Credit: @TeranUpchurch

The twice punctured complex plane ℂ - {0, 1} has as its universal cover the
upper half plane via an elliptic modular function. The question asks for a
construction (explicit formula, functional relations, or references) of the
covering map from the upper half plane onto the domain obtained from ℂ by
deleting the two ladders of points

  0, i, 2i, 3i, ...   and   1, 1+i, 1+2i, 1+3i, ...

Standard reading: a covering map between Riemann surfaces is holomorphic, so
the statement asks for a holomorphic covering map from the upper half plane
onto the punctured domain. Since the upper half plane is simply connected,
any such covering is a universal cover; its deck transformation group is the
free group on infinitely many generators, one loop around each puncture.
-/

namespace OMA.S_mo_308093

open UpperHalfPlane
open scoped Manifold

/-- The ladder of punctures: the points `n * i` and `1 + n * i` for `n : ℕ`
(the cases `n = 0` give the punctures `0` and `1`). -/
def ladderPunctures : Set ℂ :=
  {z | ∃ n : ℕ, z = (n : ℂ) * Complex.I ∨ z = 1 + (n : ℂ) * Complex.I}

/-- The upper half plane is the universal cover of the ladderly punctured
complex plane `ℂ \ ladderPunctures`: there is a holomorphic covering map from
the upper half plane onto that domain. -/
theorem main :
    ∃ p : ℍ → ℂ, MDifferentiable (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ)) p ∧
      IsCoveringMapOn p ladderPuncturesᶜ ∧ Set.range p = ladderPuncturesᶜ := by
  sorry

end OMA.S_mo_308093
