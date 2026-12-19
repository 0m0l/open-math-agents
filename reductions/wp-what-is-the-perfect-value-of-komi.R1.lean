import OMAStatements.S_wp_what_is_the_perfect_value_of_komi

/-!
# Black Lower-Bound (`7 ≤ margin`) vs. White Upper-Bound (`margin ≤ 7`) Split for `wp-what-is-the-perfect-value-of-komi`

Separates the Go perfect-komi conjecture (`komi = 7`) cleanly into its two independent strategic
obligations:
- `H1`: Black forces final margin at least `7` from the initial position;
- `H2`: White forces final margin at most `7` from the initial position.
-/

namespace OMA.R_wp_what_is_the_perfect_value_of_komi_R1

open OMA.S_wp_what_is_the_perfect_value_of_komi

/-- Black has a strategy from the initial position forcing final margin at least `7`. -/
def H1 : Prop :=
  Forces .black (fun b => 7 ≤ margin b) initial

/-- White has a strategy from the initial position forcing final margin at most `7`. -/
def H2 : Prop :=
  Forces .white (fun b => margin b ≤ 7) initial

theorem main : H1 → H2 → type_of% @OMA.S_wp_what_is_the_perfect_value_of_komi.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_wp_what_is_the_perfect_value_of_komi_R1
