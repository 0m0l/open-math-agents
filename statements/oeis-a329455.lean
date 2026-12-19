import Mathlib

/-!
# A329455: Infinite sequence with three prime sums in every five-term window
Source: https://oeis.org/A329455

The entry asks whether its lexicographically earliest infinite sequence is
well-defined. It is. The Chinese remainder theorem and Dirichlet's theorem
give an infinite sequence in which the prime sums are exactly those between
terms two indices apart. There are three such pairs in every five-term window.
Among all valid sequences, take successive least choices admitting infinite
continuation. The resulting prefix limit is valid and lexicographically least.

Validity means distinct natural entries and exactly three of the ten index
pairs giving prime sums in each window, as specified in the entry. The result
settles infinite existence, including existence of the lexicographic minimum.
Surjectivity of that minimum and the success of the local greedy algorithm
are separate questions. The supplied entry gave no proof of infinite existence.
-/

namespace OMA.S_oeis_a329455

def primePairs (a : ℕ → ℕ) (n : ℕ) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ (a (n + p.1) + a (n + p.2)).Prime)

def valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ ∀ n, (primePairs a n).card = 3

def lexLE (a b : ℕ → ℕ) : Prop :=
  a = b ∨ ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

theorem main : ∃ a : ℕ → ℕ, valid a ∧ ∀ b : ℕ → ℕ, valid b → lexLE a b := by
  sorry

end OMA.S_oeis_a329455
