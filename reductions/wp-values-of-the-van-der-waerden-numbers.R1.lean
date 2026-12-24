import OMAStatements.S_wp_values_of_the_van_der_waerden_numbers

namespace OMA.R_wp_values_of_the_van_der_waerden_numbers_R1

open OMA.S_wp_values_of_the_van_der_waerden_numbers

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  W 2 3 = 9

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  W 2 4 = 35

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  W 3 3 = 27

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_values_of_the_van_der_waerden_numbers.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_wp_values_of_the_van_der_waerden_numbers_R1
