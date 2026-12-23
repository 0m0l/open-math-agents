import OMAStatements.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-!
# Lower-Bound (`30 * 10^36 ≤ minimalCount`) vs. Upper-Bound (`minimalCount ≤ 32 * 10^36`) Split for `wp-how-many-puzzles-with-exactly-one-solution-are-minimal`

Separates the two-sided counting estimate on labelled minimal proper 9×9 sudokus cleanly into:
- `H1`: lower bound `30 * 10 ^ 36 ≤ minimalCount`;
- `H2`: upper bound `minimalCount ≤ 32 * 10 ^ 36`.
-/

namespace OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-- Lower bound on the number of labelled minimal proper 9×9 sudokus. -/
def H1 : Prop :=
  30 * 10 ^ 36 ≤ minimalCount

/-- Upper bound on the number of labelled minimal proper 9×9 sudokus. -/
def H2 : Prop :=
  minimalCount ≤ 32 * 10 ^ 36

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R2
