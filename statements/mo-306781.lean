import Mathlib

/-!
# Gray Code for Combinations

Source: https://mathoverflow.net/questions/306781
Credit: @zarnab222-dev

The question asks: are Gray Codes known for enumerating all fixed-size subsets of a given
finite set? Here a Gray code for the k-subsets of an n-set is a list containing every
k-subset exactly once in which each subset arises from the previous one by exchanging one
element for one not yet in it (s minus t has exactly one element, the sizes being equal).
This states the affirmative answer, existence, for every n <= 8 and every k <= n. The ground
set is Fin n.
-/

namespace OMA.S_mo_306781

/-- `l` lists every `k`-subset of `Fin n` exactly once, consecutive ones differing by one swap. -/
def IsGrayCode (n k : ℕ) (l : List (Finset (Fin n))) : Prop :=
  l.Nodup ∧ (∀ s : Finset (Fin n), s ∈ l ↔ s.card = k) ∧
    l.IsChain (fun s t => (s \ t).card = 1)

theorem main : ∀ n ≤ 8, ∀ k ≤ n, ∃ l : List (Finset (Fin n)), IsGrayCode n k l := by
  sorry

end OMA.S_mo_306781
