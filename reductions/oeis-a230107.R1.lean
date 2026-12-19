import OMAStatements.S_oeis_a230107

/-!
# OEIS A230107: a three-way split by the residue class modulo 9

Write step x = x + (sum of the decimal digits of x). A number is congruent to its decimal digit sum
modulo 9, so step x is congruent to 2 * x modulo 9, and every term of the trajectory of n is
congruent to 2 ^ i * n modulo 9.

The three residue classes {0}, {3, 6} and {1, 2, 4, 5, 7, 8} are each invariant under multiplication
by 2, and the trajectories of 9, 3 and 1 stay inside the first, second and third class respectively.
So a trajectory can meet the trajectory of 9 only if it starts at a multiple of 9, can meet the
trajectory of 3 only if it starts at an odd multiple of 3, and can meet the trajectory of 1 only if
it starts at a number coprime to 3. The three hypotheses below are therefore the three disjoint
sub-problems of the statement, and none of them implies another.
-/

namespace OMA.R_oeis_a230107_R1

open OMA.S_oeis_a230107

/-- Every multiple of 9 reaches the trajectory of 9. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 9 ∣ n → ∃ i j : ℕ, step^[i] n = step^[j] 9

/-- Every multiple of 3 which is not a multiple of 9 reaches the trajectory of 3. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 3 ∣ n → ¬ 9 ∣ n → ∃ i j : ℕ, step^[i] n = step^[j] 3

/-- Every number coprime to 3 reaches the trajectory of 1. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → ¬ 3 ∣ n → ∃ i j : ℕ, step^[i] n = step^[j] 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a230107.main := by
  intro hNine hSix hCop n
  rcases Nat.eq_zero_or_pos n with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    by_cases h9 : 9 ∣ n
    · obtain ⟨i, j, hij⟩ := hNine n h h9
      exact ⟨9, by simp, i, j, hij⟩
    · by_cases h3 : 3 ∣ n
      · obtain ⟨i, j, hij⟩ := hSix n h h3 h9
        exact ⟨3, by simp, i, j, hij⟩
      · obtain ⟨i, j, hij⟩ := hCop n h h3
        exact ⟨1, by simp, i, j, hij⟩

end OMA.R_oeis_a230107_R1
