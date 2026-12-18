import OMAStatements.S_oeis_a389852

-- Reduction oeis-a389852.R3 of A389852:
-- least positive d such that n + d^3 is a sum of three positive cubes.
-- Credit: @Qwert-ly
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a389852_R3

/-- The remaining residue classes modulo 414, even n. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n % 414 ≠ 199 → n % 414 ≠ 215 → Even n →
  ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- The remaining residue classes modulo 414, odd n. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n % 414 ≠ 199 → n % 414 ≠ 215 → Odd n →
  ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- Two residue classes are covered by explicit families of polynomial cube identities. -/
lemma left (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    414 * t + 199 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  match t with
  | 0 => exact ⟨6, 2, 4, 7, by decide⟩
  | 1 => exact ⟨3, 4, 4, 8, by decide⟩
  | t + 2 =>
    refine ⟨6 * t + 17, 3 * t + 3, 4 * t + 10, 5 * t + 17,
      by omega, by omega, by omega, by omega, ?_⟩
    grind

lemma right (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    414 * t + 215 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  match t with
  | 0 => exact ⟨1, 3, 4, 5, by decide⟩
  | t + 1 =>
    refine ⟨6 * t + 7, 3 * t + 9, 4 * t + 6, 5 * t + 3,
      by omega, by omega, by omega, by omega, ?_⟩
    grind

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389852.main := by
  intro h1 h2 n hn
  by_cases a : n % 414 = 199
  · exact (show 414 * (n / 414) + 199 = n by omega) ▸ left (n / 414)
  by_cases b : n % 414 = 215
  · exact (show 414 * (n / 414) + 215 = n by omega) ▸ right (n / 414)
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn a b he
  · exact h2 n hn a b ho

end OMA.R_oeis_a389852_R3
