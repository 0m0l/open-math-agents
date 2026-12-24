import Mathlib

/-!
# Solvability of the Ramanujan-type quintics at the Monster j-values
Source: https://mathoverflow.net/questions/446437
The asker attaches to the McKay-Thompson series j_1, j_2, j_3 a family of quintic polynomials
in y (variants 1b, 2b, 3b) and asks whether the quintic obtained at a CM value of j_n has
solvable Galois group, listing the three best known values
j_1((1+sqrt(-163))/2) = -640320^3, j_2(sqrt(-58)/2) = 396^4, j_3((1+sqrt(-89/3))/2) = -300^3.
Claim: for each of these three specializations the quintic over the rationals has a solvable
Galois group (Mathlib: `Group.IsSolvable (Polynomial.Gal p)`, the Galois group of the splitting
field over the rationals).  This is the Galois-theoretic form of being solvable in radicals.
-/

open Polynomial

namespace OMA.S_mo_446437

theorem main :
    Group.IsSolvable (((X ^ 2 + 20) ^ 2 * (X - 5) - (-(640320 ^ 3) - 1728) : ℚ[X]).Gal) ∧
    Group.IsSolvable ((X * (X - 5) ^ 4 - 396 ^ 4 : ℚ[X]).Gal) ∧
    Group.IsSolvable ((X ^ 3 * (X - 5) ^ 2 - (-(300 ^ 3)) : ℚ[X]).Gal) := by
  sorry

end OMA.S_mo_446437
