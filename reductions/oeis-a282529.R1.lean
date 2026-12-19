import OMAStatements.S_oeis_a282529

/-!
# Reduction of OEIS A282529

The target asserts three *famous, logically independent* properties of one constant:

  `Irrational value ∧ Transcendental ℚ value ∧ DecimalNormal value`

* `Irrational value` — the constant is not rational (a classic irrationality result).
* `Transcendental ℚ value` — it is transcendental over `ℚ` (strictly stronger than irrationality, and proved by a
  completely different method in general: no general implication relates the two for a specific constant).
* `DecimalNormal value` — its decimal expansion is normal (a measure-theoretic/statistical property, believed but
  usually open; it implies nothing about irrationality or transcendence and is not implied by them).

These are three of the most-studied independent properties a constant can have, so splitting them into three separate
targets is exactly the right decomposition: each is a major theorem in its own right, and `main` regroups them.
-/

namespace OMA.R_oeis_a282529_R1

open OMA.S_oeis_a282529

/-- The constant is irrational. -/
def H1 : Prop := Irrational value

/-- The constant is transcendental over `ℚ`. -/
def H2 : Prop := Transcendental ℚ value

/-- The decimal expansion of the constant is normal. -/
def H3 : Prop := DecimalNormal value

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282529.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a282529_R1
