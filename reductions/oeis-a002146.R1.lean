import OMAStatements.S_oeis_a002146

-- Reduction oeis-a002146.R1 of A002146: Smallest prime == 7 (mod 8) where Q(sqrt(-p)) has class number 2n+1.
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The target says, for every n >= 1, that both classes 7 mod 8 and 3 mod 8 contain a prime r with
-- Q(sqrt(-r)) of class number 2n+1, that each class has a least such prime, and that the least
-- one in the class 7 mod 8 is the smaller. Three independent parts:
-- H1 (existence in the class 7 mod 8): for every n >= 1 some prime r = 7 mod 8 has class number 2n+1.
-- H2 (existence in the class 3 mod 8): for every n >= 1 some prime r = 3 mod 8 has class number 2n+1.
-- H3 (the conjecture of the entry): for every n >= 1 the least prime of the first kind is smaller
--   than the least prime of the second kind.
-- main: a nonempty set of natural numbers has a least element, its sInf, so H1 and H2 give the two
-- least elements and H3 compares them.

open OMA.S_oeis_a002146

namespace OMA.R_oeis_a002146_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, r.Prime ∧ r % 8 = 7 ∧ HasClassNumber r (2 * n + 1)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, r.Prime ∧ r % 8 = 3 ∧ HasClassNumber r (2 * n + 1)

def H3 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ p q : ℕ,
  IsLeast {r : ℕ | r.Prime ∧ r % 8 = 7 ∧ HasClassNumber r (2 * n + 1)} p →
    IsLeast {r : ℕ | r.Prime ∧ r % 8 = 3 ∧ HasClassNumber r (2 * n + 1)} q → p < q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a002146.main := by
  intro h1 h2 h3 n hn
  obtain ⟨p, hp⟩ := h1 n hn
  obtain ⟨q, hq⟩ := h2 n hn
  have l7 : IsLeast {r : ℕ | r.Prime ∧ r % 8 = 7 ∧ HasClassNumber r (2 * n + 1)}
      (sInf {r : ℕ | r.Prime ∧ r % 8 = 7 ∧ HasClassNumber r (2 * n + 1)}) :=
    ⟨Nat.sInf_mem ⟨p, hp⟩, mem_lowerBounds.mpr fun _ he => Nat.sInf_le he⟩
  have l3 : IsLeast {r : ℕ | r.Prime ∧ r % 8 = 3 ∧ HasClassNumber r (2 * n + 1)}
      (sInf {r : ℕ | r.Prime ∧ r % 8 = 3 ∧ HasClassNumber r (2 * n + 1)}) :=
    ⟨Nat.sInf_mem ⟨q, hq⟩, mem_lowerBounds.mpr fun _ he => Nat.sInf_le he⟩
  exact ⟨_, _, l7, l3, h3 n hn _ _ l7 l3⟩

end OMA.R_oeis_a002146_R1
