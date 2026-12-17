import OMAStatements.S_oeis_a248004

-- Reduction oeis-a248004.R1 of A248004: Least positive integer m with prime(m*n) == 1 (mod m+n).
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The target lists four parts of Sun's conjecture: for n > 0 some m > 0 with prime(m*n) = 1 mod m+n;
-- for n > 2 some such m with m <= n(n-1)/2; and the same two with -1 in place of 1. The bounded
-- parts give the unbounded ones whenever n > 2, so only the cases n = 1 and n = 2 are extra.
-- H1 (conjecture (i), n > 2): there is 0 < m <= n(n-1)/2 with prime(m*n) = 1 (mod m+n).
-- H2 (conjecture (ii), n > 2): there is 0 < m <= n(n-1)/2 with prime(m*n) = -1 (mod m+n).
-- H3 (elementary, the remaining cases n = 1 and n = 2 of both parts).
-- main: a case split on 2 < n. For n > 2 the bounded statements are weakened to the unbounded ones,
-- and for n = 1, 2 the four cases of H3 are used.

open OMA.S_oeis_a248004

namespace OMA.R_oeis_a248004_R1

def H1 : Prop := ∀ n : ℕ, 2 < n →
  ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) / 2 ∧ prime (m * n) ≡ 1 [MOD m + n]

def H2 : Prop := ∀ n : ℕ, 2 < n →
  ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) / 2 ∧ m + n ∣ prime (m * n) + 1

def H3 : Prop :=
  (∃ m : ℕ, 0 < m ∧ prime (m * 1) ≡ 1 [MOD m + 1]) ∧
    (∃ m : ℕ, 0 < m ∧ prime (m * 2) ≡ 1 [MOD m + 2]) ∧
    (∃ m : ℕ, 0 < m ∧ m + 1 ∣ prime (m * 1) + 1) ∧
    (∃ m : ℕ, 0 < m ∧ m + 2 ∣ prime (m * 2) + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a248004.main := by
  intro h1 h2 h3
  obtain ⟨e1, e2, f1, f2⟩ := h3
  refine ⟨fun n hn => ?_, h1, fun n hn => ?_, h2⟩
  · by_cases h : 2 < n
    · exact (h1 n h).imp fun m hm => ⟨hm.1, hm.2.2⟩
    · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
      · exact e1
      · exact e2
  · by_cases h : 2 < n
    · exact (h2 n h).imp fun m hm => ⟨hm.1, hm.2.2⟩
    · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
      · exact f1
      · exact f2

end OMA.R_oeis_a248004_R1
