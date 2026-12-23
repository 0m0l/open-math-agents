import FormalConjectures.Wikipedia.SnakeInTheBox

namespace OMA.R_SnakeInBox_coil_small_dimensions_R3

open SnakeInBox

-- Credit: @bigdegenenergy.

/-- The three-dimensional cube has maximum induced cycle length six. -/
def H1 : Prop := LongestCoilInTheBox 3 = 6

/-- The remaining dimensions not covered by the dimension-zero theorem. -/
def H2 : Prop :=
  LongestCoilInTheBox 1 = 0 ∧ LongestCoilInTheBox 2 = 4 ∧
  LongestCoilInTheBox 4 = 8 ∧ LongestCoilInTheBox 5 = 14 ∧
  LongestCoilInTheBox 6 = 26 ∧ LongestCoilInTheBox 7 = 48 ∧
  LongestCoilInTheBox 8 = 96

theorem main : H1 → H2 → type_of% @SnakeInBox.coil_small_dimensions := by
  intro h3 hrest
  obtain ⟨h1, h2, h4, h5, h6, h7, h8⟩ := hrest
  change List.map LongestCoilInTheBox [0, 1, 2, 3, 4, 5, 6, 7, 8] =
    [0, 0, 4, 6, 8, 14, 26, 48, 96]
  change LongestCoilInTheBox 3 = 6 at h3
  simp only [List.map_cons, List.map_nil, coil_zero_zero, h1, h2, h3, h4, h5, h6, h7, h8]

end OMA.R_SnakeInBox_coil_small_dimensions_R3
