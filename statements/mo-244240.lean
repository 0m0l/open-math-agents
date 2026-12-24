import Mathlib

/-!
# Compactness of the level sets of the planar Kepler problem
Source: https://mathoverflow.net/questions/244240
The asker asks how restrictive the compactness hypothesis of the Liouville-Arnold theorem is,
and whether the Kepler problem with an open orbit (energy above zero) can be treated by it.
Phase space: points `(q1, q2, p1, p2)` with `q = (q1, q2) ≠ 0`. The two commuting integrals are
the energy `H = |p|^2/2 - 1/|q|` and the angular momentum `L = q1 p2 - q2 p1`.
Claim: for every nonzero angular momentum `l`, the joint level set `{H = E, L = l}` is compact
if and only if `E < 0`. So for open orbits (`E ≥ 0`) the compactness hypothesis fails and the
theorem does not apply directly, while for every bound orbit it does.
-/

namespace OMA.S_mo_244240

/-- Joint level set of energy and angular momentum of the planar Kepler problem
(coordinates `(q1, q2, p1, p2)`, with the collision `q = 0` removed from phase space). -/
def levelSet (E l : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {z | (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧
    (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / 2 - 1 / Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) = E ∧
    z.1 * z.2.2.2 - z.2.1 * z.2.2.1 = l}

theorem main : ∀ E l : ℝ, l ≠ 0 → (IsCompact (levelSet E l) ↔ E < 0) := by
  sorry

end OMA.S_mo_244240
