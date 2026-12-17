import OMAStatements.S_mo_357028

/-!
# Reduction of `mo-357028`

The target establishes a **sharp inequality with an attained constant**, in three parts:

1. `IsLeast {C | ∀ u, Admissible u → sqNorm u ≤ C * energy u} (1 / (2π²))` — `1/(2π²)` is the **least** admissible
   constant: the inequality holds for it, and no smaller constant works.
2. `Admissible extremal` — the distinguished function `extremal` **satisfies the admissibility hypothesis** (so it is a
   legitimate test function, not a vacuous witness).
3. `sqNorm extremal = 1 / (2π²) * energy extremal` — the extremal **attains equality** in the inequality.

These are independent obligations of different kinds: (1) is a universal inequality *plus* a sharpness statement, (2) is a
hypothesis check on a specific function, and (3) is an equality showing the constant is attained rather than merely a
supremum. In particular (1) alone does not guarantee the extremiser exists, and (2)+(3) alone say nothing about
minimality of the constant. Splitting isolates the hard analytic core (the sharp inequality) from the two construction
checks; `main` regroups them.
-/

namespace OMA.R_mo_357028_R1

open MeasureTheory

open OMA.S_mo_357028

/-- `1/(2π²)` is the least constant for which the inequality holds. -/
def H1 : Prop :=
  IsLeast {C : ℝ | ∀ u : ℝ × ℝ → ℝ, Admissible u → sqNorm u ≤ C * energy u}
    (1 / (2 * Real.pi ^ 2))

/-- The extremal function is admissible. -/
def H2 : Prop := Admissible extremal

/-- The extremal function attains equality. -/
def H3 : Prop := sqNorm extremal = 1 / (2 * Real.pi ^ 2) * energy extremal

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_357028.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_357028_R1
