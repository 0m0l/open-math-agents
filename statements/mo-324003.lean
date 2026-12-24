import Mathlib

/-!
Source: https://mathoverflow.net/questions/324003

Question 2 asks how to compute the growth function of a finite group for a
given set of generators. Its value at `n` counts the elements expressible
as a product of `n` generators and of no fewer generators.

The algorithm starts with the identity. At each step it adds all left
products of a generator with an element already reached. It counts the
new elements at each step. These counts equal the growth function, and
all counts at indices at least the order of the group are zero.
-/

namespace OMA.S_mo_324003

variable {G : Type} [Group G] [DecidableEq G]

/-- Products of exactly the specified number of generators. -/
def HasWord (S : Finset G) (n : ℕ) (g : G) : Prop :=
  ∃ w : List G, w.length = n ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = g

/-- Extend the set of reached elements by one multiplication. -/
def extend (S reached : Finset G) : Finset G :=
  reached ∪ S.biUnion (fun s => reached.image (fun g => s * g))

/-- Elements reached within the specified number of steps. -/
def reached (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => extend S (reached S n)

/-- Count the elements reached for the first time at step `n`. -/
def countNew (S : Finset G) : ℕ → ℕ
  | 0 => (reached S 0).card
  | n + 1 => (reached S (n + 1) \ reached S n).card

/-- The growth function specified by shortest products in the question. -/
noncomputable def growth [Fintype G] (S : Finset G) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun g =>
    HasWord S n g ∧ ∀ m < n, ¬ HasWord S m g)).card

theorem main :
    ∀ [Fintype G] (S : Finset G) (n : ℕ),
    countNew S n = growth S n ∧ (Fintype.card G ≤ n → countNew S n = 0) := by
  sorry

end OMA.S_mo_324003
