import Mathlib

namespace OMA.S_mo_75729

/-- The 8 Moore neighbors of a cell `(x, y)` in `ℤ × ℤ`. -/
def mooreNeighbors (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(p.1 - 1, p.2 - 1), (p.1 - 1, p.2), (p.1 - 1, p.2 + 1),
   (p.1, p.2 - 1),                     (p.1, p.2 + 1),
   (p.1 + 1, p.2 - 1), (p.1 + 1, p.2), (p.1 + 1, p.2 + 1)]

/-- Number of live neighbors of cell `p` in configuration `c`. -/
def liveNeighborCount (c : ℤ × ℤ → Bool) (p : ℤ × ℤ) : ℕ :=
  ((mooreNeighbors p).filter (fun q => c q)).length

/-- Conway's Game of Life update rule on the Cantor space `ℤ × ℤ → Bool`. -/
def gameOfLife (c : ℤ × ℤ → Bool) : ℤ × ℤ → Bool :=
  fun p =>
    let k := liveNeighborCount c p
    if c p then (k == 2 || k == 3) else (k == 3)

/-- Two discrete topological dynamical systems on `ℤ × ℤ → Bool` are topologically conjugate
if there is a homeomorphism `h` intertwining their update maps. -/
def TopologicallyConjugate (f g : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool)) : Prop :=
  ∃ h : (ℤ × ℤ → Bool) ≃ₜ (ℤ × ℤ → Bool), ∀ c, g (h c) = h (f c)

/-- The set of discrete topological dynamical systems on the Cantor space `ℤ × ℤ → Bool`
that are topologically conjugate to Conway's Game of Life is uncountable.
In particular, topological conjugacy alone does not force a system to lie in any countable
class such as computable automata. -/
theorem main :
    ¬ Set.Countable {g : (ℤ × ℤ → Bool) → (ℤ × ℤ → Bool) | TopologicallyConjugate gameOfLife g} := by
  sorry

end OMA.S_mo_75729
