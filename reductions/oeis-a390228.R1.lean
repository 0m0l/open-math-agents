import OMAStatements.S_oeis_a390228

-- Reduction oeis-a390228.R1 of A390228: Least positive integer m such that the n numbers c(0),...,c(n-1) are incongruent modulo m, where c(k) = A000521(k).
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The target says two things at once for every n > 4: a least discriminator exists, and it is
-- a prime. The split separates them.
-- H1 (separation): for every n > 4 some modulus separates the n transformed coefficients
--   c(i) * (c(i) - 1), i < n, pairwise. This is the elementary half of the target: finitely
--   many pairwise distinct natural numbers are separated by one modulus (a prime power larger
--   than all of them that divides no nonzero difference), so the set of discriminators is
--   nonempty. It says nothing about which modulus comes first.
-- H2 (open core, the conjecture of the entry): for every n > 4 the least discriminator is prime.
-- main: a nonempty set of natural numbers has a least element, namely its sInf, and H2 turns
--   that least element into a prime.

open OMA.S_oeis_a390228

namespace OMA.R_oeis_a390228_R1

def H1 : Prop := ∀ n : ℕ, 4 < n → ∃ d : ℕ, Discriminates n d

def H2 : Prop := ∀ n : ℕ, 4 < n → ∀ m : ℕ, IsLeast {d : ℕ | Discriminates n d} m → m.Prime

/-- A nonempty set of natural numbers has a least element, its sInf. -/
private lemma least_sInf {s : Set ℕ} (h : s.Nonempty) : IsLeast s (sInf s) :=
  ⟨Nat.sInf_mem h, mem_lowerBounds.mpr fun _ he => Nat.sInf_le he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390228.main := by
  intro h1 h2 n hn
  obtain ⟨d, hd⟩ := h1 n hn
  have hleast : IsLeast {d : ℕ | Discriminates n d} (sInf {d : ℕ | Discriminates n d}) :=
    least_sInf ⟨d, hd⟩
  exact ⟨_, hleast, h2 n hn _ hleast⟩

end OMA.R_oeis_a390228_R1
