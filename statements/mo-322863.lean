import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Evolving finite lattices by one-bit mutations

Source: Joseph Van Name, MathOverflow 322863,
https://mathoverflow.net/questions/322863
Credit: @fallen-blossom

Here is a (1+1) evolutionary algorithm for lattices. The chromosome is
the membership bit vector of a family of subsets of a finite set. Lock a
prescribed collection P, including the whole set. Try a bit flip, keeping
it only when fitness increases strictly. In each sweep visit the bits in
a fresh random permutation. More generally, any order covering every bit
works. Fitness is 1/(1+loss). The loss uses only intersections of pairs
in the current family. Prioritize missing intersections by size, breaking
ties with any injective numbering. The largest priority is the loss,
with zero for no missing intersections.

For example, on five points encode subsets as masks with the low bit first.
In one run, with the mask number breaking ties and {3,10,11,29,31}
locked, we started at {2,3,6,8,10,11,22,29,30,31}. Accepted flips were
30 (delete), then 20,9,4,1,0 (insert). Losses were 125,85,74,37,34,1,0.
The result is a 14-element nondistributive lattice. In mask notation,
1 meet (4 join 8) is 1, whereas (1 meet 4) join (1 meet 8) is 0.
The theorem below gives the convergence guarantee for all initial
chromosomes, tie breakers and random draws of the sweeps.

The output order is inclusion. Meets are intersections. A join is found
by taking a smallest-cardinality common upper bound in the output family.
The procedure need not yield the least closure system containing P.
-/

namespace OMA.S_mo_322863

open Finset

abbrev Family (α : Type) := Finset (Finset α)

variable {α : Type} [DecidableEq α] {N : ℕ}

def gaps (F : Family α) : Family α :=
  ((F ×ˢ F).image fun p => p.1 ∩ p.2) \ F

def priority (code : Finset α → Fin N) (x : Finset α) : ℕ :=
  x.card * N + (code x).val + 1

def loss (code : Finset α → Fin N) (F : Family α) : ℕ :=
  (gaps F).sup (priority code)

def flip (F : Family α) (x : Finset α) : Family α :=
  if x ∈ F then F.erase x else insert x F

def step (code : Finset α → Fin N) (P F : Family α) (x : Finset α) : Family α :=
  if x ∈ P then F
  else if loss code (flip F x) < loss code F then flip F x else F

def evolve (code : Finset α → Fin N) (P F : Family α)
    (order : ℕ → List (Finset α)) : ℕ → Family α
  | 0 => F
  | i+1 => (order i).foldl (step code P) (evolve code P F order i)

/-- Explicit lattice laws in the inherited order. -/
def IsOutput (F : Family α) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ∩ b ∈ F ∧
    ∃ c ∈ F, a ⊆ c ∧ b ⊆ c ∧ ∀ d ∈ F, a ⊆ d → b ⊆ d → c ⊆ d

theorem main :
    ∀ (α : Type) [DecidableEq α] [Fintype α] (N : ℕ) (code : Finset α → Fin N),
      Function.Injective code → ∀ P F : Family α, Finset.univ ∈ P → P ⊆ F →
      ((loss code F = 0 ↔ IsOutput F) ∧
       (loss code F ≠ 0 → ∃ x, loss code (step code P F x) < loss code F) ∧
       (∀ order : ℕ → List (Finset α), (∀ i x, x ∈ order i) →
         ∀ n, let G := evolve code P F order n
              P ⊆ G ∧ loss code G ≤ loss code F - n ∧
              (loss code F ≤ n → IsOutput G ∧ ∀ x, step code P G x = G))) := by
  sorry

end OMA.S_mo_322863
