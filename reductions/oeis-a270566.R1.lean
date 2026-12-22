import OMAStatements.S_oeis_a270566

-- Reduction oeis-a270566.R1 of A270566: Number of ordered ways to write n as x^4 + y*(3y+1)/2 + z*(7z+1)/2, where x, y and z are integers with x nonnegative.
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Sun's conjecture has two parts, for every n >= 0: the number of representations
-- n = x^4 + y(3y+1)/2 + z(7z+1)/2 is positive, and it equals 1 only for the 19 listed values.
-- The two parts ask for different things (existence against uniqueness), so one hypothesis per part:
-- H1 (positivity): every n >= 0 has at least one representation.
-- H2 (value one): a unique representation forces n to be one of the 19 listed values.
-- main regroups the two parts for each n.

open OMA.S_oeis_a270566

namespace OMA.R_oeis_a270566_R1

def H1 : Prop := ∀ n : ℕ, 0 < a n

def H2 : Prop := ∀ n : ℕ, a n = 1 →
  n ∈ ({0, 24, 47, 63, 78, 79, 143, 153, 325, 494, 949, 1079, 3328, 4335, 5609, 7949, 7967,
    8888, 9665} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270566.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a270566_R1
