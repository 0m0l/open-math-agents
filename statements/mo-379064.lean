import Mathlib

/-!
# A module realization of the Kauffman skein category

Source: https://mathoverflow.net/questions/379064

The question and its comments ask whether the unoriented framed skein category
for the Kauffman sign ε = +1 has a nontrivial linear monoidal functor to
modules over a Hopf algebra. The comments allow a specialization. We give a
specialization over ℂ and use ℂ itself as the Hopf algebra, so that its modules
are complex vector spaces. The monoidal functor need not preserve the ordinary
symmetric braiding of vector spaces.

We state the existence of the functor in generators-and-relations form.
Mousaaid and Savage, https://arxiv.org/abs/2010.13598, §§5 and 8.2–8.4, give the
presentation of framed tangles by (R0), (FR1), (R2), (R3). The generator is
sent to a two-dimensional vector space. Its cup, cap, and the two crossings
are given in a tensor product basis. The equations below check both snakes,
both cap slides, the curl relations, both inverse relations, the braid
relation, and the three skein quotient relations. By the presentation these
are the data of a linear monoidal functor. A nonscalar crossing ensures that
the action on tangles is nontrivial.

We impose the dimension formula δ = 1 − (t + t⁻¹)/z as printed in the
question. Capping its skein diagram also gives z(δ + 1) = t + t⁻¹, as in
equation (8.1) of the paper. At δ = 0 both formulas agree.
-/

namespace OMA.S_mo_379064

abbrev Pair := Bool × Bool
abbrev Triple := Bool × Bool × Bool
abbrev Crossing := Matrix Pair Pair ℂ
abbrev Bend := Pair → ℂ

noncomputable def onLeft (R : Crossing) : Matrix Triple Triple ℂ :=
  fun a b => if a.2.2 = b.2.2 then R (a.1, a.2.1) (b.1, b.2.1) else 0

noncomputable def onRight (R : Crossing) : Matrix Triple Triple ℂ :=
  fun a b => if a.1 = b.1 then R a.2 b.2 else 0

noncomputable def snakeLeft (U A : Bend) : Matrix Bool Bool ℂ :=
  fun a b => ∑ j : Bool, U (a, j) * A (j, b)

noncomputable def snakeRight (U A : Bend) : Matrix Bool Bool ℂ :=
  fun a b => ∑ j : Bool, A (a, j) * U (j, b)

noncomputable def capLeft (A : Bend) (R : Crossing) : Matrix Bool Triple ℂ :=
  fun d a => ∑ j : Bool, A (a.1, j) * R (j, d) a.2

noncomputable def capRight (A : Bend) (R : Crossing) : Matrix Bool Triple ℂ :=
  fun d a => ∑ j : Bool, R (d, j) (a.1, a.2.1) * A (j, a.2.2)

noncomputable def curlLeft (U A : Bend) (R : Crossing) : Matrix Bool Bool ℂ :=
  fun a b => ∑ j : Bool, ∑ k : Bool, ∑ l : Bool,
    U (j, k) * R (l, a) (k, b) * A (j, l)

noncomputable def curlRight (U A : Bend) (R : Crossing) : Matrix Bool Bool ℂ :=
  fun a b => ∑ j : Bool, ∑ k : Bool, ∑ l : Bool,
    U (j, k) * R (a, l) (b, j) * A (l, k)

noncomputable def cupCap (U A : Bend) : Crossing :=
  fun a b => U a * A b

noncomputable def loop (U A : Bend) : ℂ :=
  ∑ p : Pair, A p * U p

/-- The Kauffman normalization has a nontrivial action on complex vector
spaces at a specialization with invertible skein and twist parameters. -/
theorem main :
    ∃ (z t δ : ℂ) (U A : Bend) (R S : Crossing),
      z ≠ 0 ∧ t ≠ 0 ∧ δ = 1 - (t + t⁻¹) / z ∧
      snakeLeft U A = 1 ∧ snakeRight U A = 1 ∧
      capLeft A R = capRight A S ∧ capLeft A S = capRight A R ∧
      curlLeft U A R = t • (1 : Matrix Bool Bool ℂ) ∧
      curlRight U A R = t • (1 : Matrix Bool Bool ℂ) ∧
      curlLeft U A S = t⁻¹ • (1 : Matrix Bool Bool ℂ) ∧
      curlRight U A S = t⁻¹ • (1 : Matrix Bool Bool ℂ) ∧
      R * S = 1 ∧ S * R = 1 ∧
      onLeft R * onRight R * onLeft R = onRight R * onLeft R * onRight R ∧
      R + S = z • (1 + cupCap U A) ∧
      loop U A = δ ∧
      (∀ a : ℂ, R ≠ a • (1 : Crossing)) := by
  sorry

end OMA.S_mo_379064
