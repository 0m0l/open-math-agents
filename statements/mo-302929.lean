import Mathlib

/-!
# A largest lattice of bounded VC dimension

Source: https://mathoverflow.net/questions/302929 (Bogdan Chornomaz, Lviv Scottish Book)
Original manuscript: https://www.math.lviv.ua/szkocka/images/1/image88.jpg
Credit: @saphitv

The manuscript takes the product of k copies of the (n+1)-element chain.
A largest lattice means one of maximum cardinality among the eligible finite
lattices. Ties are allowed. For lattice VC dimension we use shattering in the
canonical representation by sets of join-irreducibles below each element,
as in Chornomaz, “Extremal problems for lattices with bounded VC dim”, slide 5.
-/

namespace OMA.S_mo_302929

/-- A set of join-irreducibles is shattered if all of its subsets are
the trace of the principal ideal below some lattice element. -/
def Shattered {L : Type*} [Lattice L] (s : Finset L) : Prop :=
  (∀ j ∈ s, SupIrred j) ∧
  ∀ t : Finset L, t ⊆ s → ∃ x : L, ∀ j ∈ s, j ≤ x ↔ j ∈ t

def VCAtMost (L : Type*) [Lattice L] (k : ℕ) : Prop :=
  ∀ s : Finset L, Shattered s → s.card ≤ k

noncomputable def JoinCount (L : Type*) [Lattice L] : ℕ := Nat.card {j : L // SupIrred j}
noncomputable def MeetCount (L : Type*) [Lattice L] : ℕ := Nat.card {j : L // InfIrred j}

/-- The grid is the product of k copies of the chain with n+1 elements. -/
abbrev Grid (n k : ℕ) := Fin k → Fin (n + 1)

def Admissible (L : Type*) [Lattice L] (n k : ℕ) : Prop :=
  VCAtMost L k ∧ JoinCount L ≤ n * k ∧ MeetCount L ≤ n * k

theorem main : ∀ n k : ℕ, 0 < n → 0 < k →
    Admissible (Grid n k) n k ∧
    ∀ (L : Type) [Lattice L] [Fintype L] [Nonempty L],
      Admissible L n k → Nat.card L ≤ Nat.card (Grid n k) := by
  sorry

end OMA.S_mo_302929
