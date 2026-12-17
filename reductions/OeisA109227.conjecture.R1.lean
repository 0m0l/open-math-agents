import FormalConjectures.OEIS.«109227»

/-! A prime term larger than 11 at an index other than 121 gives the required witness. -/

namespace OMA.R_OeisA109227_conjecture_R1

open OeisA109227 (a)

/-- A term larger than 11 is prime at an index other than 121. -/
def H1 : Prop :=
  ∃ n : ℕ, 11 < a n ∧ n ≠ 121 ∧ (a n).Prime

/-- The terms at indices 0, 1, and 2 are at most 11. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 2 → a n ≤ 11

theorem main : H1 → H2 → type_of% @OeisA109227.conjecture := by
  rintro ⟨n, hlarge, hne121, hprime⟩ hsmall
  have hn : 2 < n := by
    by_contra h
    exact (Nat.not_lt_of_ge (hsmall n (Nat.le_of_not_gt h))) hlarge
  exact ⟨n, by omega, by omega, hne121, hprime⟩

end OMA.R_OeisA109227_conjecture_R1
