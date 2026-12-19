import OMAStatements.S_mo_397234
import Mathlib

-- Disproof of mo-397234 (finite orbits of the binary-to-Zeckendorf bijection, OEIS A048680)
-- Original proof: @t1c1 (Thomas Ciszek); this is a shorter version of it.
-- 115544 = 11100001101011000 in binary. The substitution gives the word
-- 101010000010100100101000 (24 letters, final 0 removed), whose ones carry the Fibonacci
-- weights 75025, 28657, 10946, 610, 233, 55, 13 and 5. These add up to 115544, so 115544 is a
-- fixed point of the bijection and its orbit is finite, but it is not on the listed orbits.
-- Other finite orbits found by search (checked with `decide +kernel` in the original proof):
-- the 3-cycle 7334, 10521, 8625 and a 7-cycle through 1046836. As a check on the reading of
-- the definition, φ 13 = 19 as in the question.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397234.main) := fun h => by
  simpa using (Set.ext_iff.1 h 115544).1 ⟨by norm_num, 1, one_pos, by decide +kernel⟩
