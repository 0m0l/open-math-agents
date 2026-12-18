import Mathlib

/-!
# Incidence-only theorems of the Euclidean plane that fail in the complex plane
Source: https://mathoverflow.net/questions/108588

The asker wants to know whether there are theorems of Euclidean plane geometry, stated purely in
the language of incidence (points, lines, "a point lies on a line"), that cannot be proved from
incidence-type axioms alone and genuinely need betweenness or congruence.

Answer formalized here (an explicit example): the Sylvester-Gallai theorem.
A point of the plane is a pair, a line is the solution set of `a*x + b*y = c` with `(a,b) ≠ (0,0)`,
and a line is ordinary for a finite set `S` when it contains exactly two points of `S`.

1. Over the real plane: every finite non-collinear set of points has an ordinary line.
2. Over the complex plane (a plane satisfying all affine incidence axioms, Pappus, Desargues, and
   having characteristic zero): there is a non-collinear set of 9 points (the Hesse configuration,
   the 9 inflection points of a cubic) with no ordinary line.

For nine points, the statement "any 9 points not all on a line have a line through exactly two of
them" is one first-order sentence in the language of incidence geometry; it is true for the real
plane and false for the complex plane. So it cannot be derived from any incidence axioms that
the complex plane also satisfies, although it is a theorem of Euclidean (ordered) geometry.
-/

namespace OMA.S_mo_108588

theorem main :
    (∀ S : Finset (ℝ × ℝ),
        (¬ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z ∈ S, a * z.1 + b * z.2 = c) →
        ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
          {z : ℝ × ℝ | z ∈ S ∧ a * z.1 + b * z.2 = c}.ncard = 2) ∧
    (∃ S : Finset (ℂ × ℂ), S.card = 9 ∧
        (¬ ∃ a b c : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z ∈ S, a * z.1 + b * z.2 = c) ∧
        ∀ a b c : ℂ, (a ≠ 0 ∨ b ≠ 0) →
          {z : ℂ × ℂ | z ∈ S ∧ a * z.1 + b * z.2 = c}.ncard ≠ 2) := by
  sorry

end OMA.S_mo_108588
