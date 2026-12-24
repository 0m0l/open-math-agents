import Mathlib

/-!
Source: https://mathoverflow.net/questions/163655
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the finite-dimensional algebraic core (Euler-Poincare principle) for a
three-term complex, not the infinite-dimensional basic de Rham complex. It
answers how the Euler number (E) can be computed without identifying the
cohomology with that of M: for a complex V0 -> V1 -> V2 of finite-dimensional
spaces (as for the invariant basic forms of the Hopf bundle in degrees 0, 1, 2
after reducing to a finite-dimensional invariant model), the alternating sum
of the dimensions of the cohomology groups equals the alternating sum of the
dimensions of the cochain spaces, whatever the differentials are.
-/

namespace OMA.S_mo_163655

theorem main :
  ∀ (K : Type) [Field K] (V0 V1 V2 : Type)
    [AddCommGroup V0] [Module K V0] [FiniteDimensional K V0]
    [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1]
    [AddCommGroup V2] [Module K V2] [FiniteDimensional K V2]
    (d0 : V0 →ₗ[K] V1) (d1 : V1 →ₗ[K] V2), d1 ∘ₗ d0 = 0 →
    LinearMap.range d0 ≤ LinearMap.ker d1 ∧
    Module.finrank K (LinearMap.range d0) ≤ Module.finrank K (LinearMap.ker d1) ∧
    ((Module.finrank K (LinearMap.ker d0) : ℤ)
      - ((Module.finrank K (LinearMap.ker d1) : ℤ) - Module.finrank K (LinearMap.range d0))
      + ((Module.finrank K V2 : ℤ) - Module.finrank K (LinearMap.range d1))
      = (Module.finrank K V0 : ℤ) - Module.finrank K V1 + Module.finrank K V2) := by
  sorry

end OMA.S_mo_163655
