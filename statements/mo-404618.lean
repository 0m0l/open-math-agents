import Mathlib

open Function

namespace OMA.S_mo_404618

abbrev Cell := ℤ × ℤ

structure Ant where
  position : Cell
  direction : Cell
  deriving DecidableEq

structure Configuration where
  black : Finset Cell
  first : Ant
  second : Ant

def toggle (black : Finset Cell) (p : Cell) : Finset Cell :=
  if p ∈ black then black.erase p else insert p black

def moveAnt (black : Finset Cell) (ant : Ant) : Ant :=
  let (dx, dy) := ant.direction
  let (x, y) := ant.position
  let (u, v) := if ant.position ∈ black then (-dy, dx) else (dy, -dx)
  ⟨(x + u, y + v), (u, v)⟩

/-- Both ants turn using the old board and move simultaneously. The parity
hypotheses give opposite checkerboard parities, so they never share a cell. -/
def step (s : Configuration) : Configuration :=
  ⟨toggle (toggle s.black s.first.position) s.second.position,
    moveAnt s.black s.first, moveAnt s.black s.second⟩

def initial (p q : Cell) : Configuration :=
  ⟨∅, ⟨p, (0, 1)⟩, ⟨q, (0, 1)⟩⟩

/-- The board and both ant states return, with the ants interchangeable. -/
def Returns (p q : Cell) (t : ℕ) : Prop :=
  let start := initial p q
  let finish := (step^[t]) start
  finish.black = start.black ∧
    ((finish.first = start.first ∧ finish.second = start.second) ∨
      (finish.first = start.second ∧ finish.second = start.first))

/-- MathOverflow 404618. For two north-facing ants on an initially white
plane, an odd horizontal and even vertical separation forces any least
positive return time to be four times an odd number. -/
theorem main :
    ∀ p q : Cell, Odd (p.1 - q.1).natAbs → Even (p.2 - q.2).natAbs →
      ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns p q t} T →
        ∃ k : ℕ, T = 4 * (2 * k + 1) := by
  sorry

end OMA.S_mo_404618
