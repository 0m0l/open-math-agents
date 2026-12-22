import Mathlib

/-! Source: https://mathoverflow.net/questions/286234 -/

namespace OMA.S_mo_286234

open Function

/-- The invariant orbits of exact period n, with cyclic rotations identified. -/
def InvariantOrbits (f : ℕ+ → ℕ+) (n : ℕ) :=
  Set.range fun x : {x : ℕ+ // minimalPeriod f x = n} => periodicOrbit f x.val

/-- The points of exact period n are in bijection with the n positions in each invariant orbit of exact period n. -/
theorem main : ∀ (f : ℕ+ → ℕ+) (n : ℕ), 0 < n →
    Nonempty ({x : ℕ+ // minimalPeriod f x = n} ≃ InvariantOrbits f n × Fin n) := by sorry

end OMA.S_mo_286234
